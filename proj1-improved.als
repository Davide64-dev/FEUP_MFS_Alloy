
--===============================================
-- M.EIC037: Formal Methods for Critical Systems
-- 2024/2025
--
-- Mini Project 1
--
-- Group Members:  <your names and student numbers here>
--
--===============================================

enum Status {External, Fresh, Active, Purged}
enum Priority {Low, Medium, High}

sig Time {
  tick: Int
}

abstract sig Object {}

sig Tag {}

sig Message extends Object {
  var status: lone Status,
  var lastModified: Time,
  var tags: set Tag,
  var priority: lone Priority,
}

sig Mailbox extends Object {
  var messages: set Message  
}

-- Mail application
one sig Mail {
  -- system mailboxes
  inbox: Mailbox,
  drafts: Mailbox,
  trash: Mailbox,
  sent: Mailbox,
  -- user mailboxes
  var uboxes: set Mailbox,

  var op: lone Operator -- added for tracking purposes only
}

-- added for convenience, to track the operators applied during 
-- a system execution 
enum Operator {CMB, DMB, CM, GM, SM, DM, MM, ET, AT, RT}

-- Since we have only one Mail app, it is convenient to have
-- a global shorthand for its system mailboxes
fun sboxes : set Mailbox { Mail.inbox + Mail.drafts + Mail.trash + Mail.sent }

------------------------------
-- Frame condition predicates
------------------------------

-- You can use these predicates in the definition of the operators

-- the status of the messages in M is unchanged from a state to the next
pred noStatusChange [M: set Message] {
  all m: M | m.status' = m.status
}

pred noPriorityChange [M: set Message] {
  all m: M | m.priority' = m.priority
}

-- the set of messages in each mailbox in MB is unchanged from a state to the next
pred noMessageChange [MB: set Mailbox] {
  all mb: MB | mb.messages' = mb.messages
}

-- the set of user-defined mailboxes is unchanged from a state to the next
pred noUserboxChange {
  Mail.uboxes' = Mail.uboxes
}

-- the set of tags in each message in T is unchanged from a state to the next
pred noTagChange [M: set Message] {
  all t: M | t.tags' = t.tags
}

pred inSystemMailbox [m: Message] {
  m in Mail.inbox.messages or m in Mail.drafts.messages or m in Mail.trash.messages or m in Mail.sent.messages
}

-------------
-- Operators
-------------

/* Leave the constraint on Mail.op' in the operators.
   It is there to track the applied operators in each trace  
*/

pred changePriority [m: Message, p: Priority] {
  -- Pre condition
  m.priority != p

  -- Post condition
  m.priority' = p

  -- Frame conditions
  noStatusChange[Message]
  noMessageChange[Mailbox]
  noUserboxChange
}

-- createMessage 
pred createMessage [m: Message, p: Priority] {
  -- Precondition: Message must be Fresh
  m.status = Fresh

  m.status' = Active
  m.priority' = p
  m in Mail.drafts.messages' -- Message placed in drafts mailbox

  -- Frame conditions: Other messages and mailboxes remain unchanged
  noStatusChange[Message - m]
  noMessageChange[Mailbox - Mail.drafts]
  noUserboxChange
  noTagChange[Message]

  -- Track the operator applied
  Mail.op' = CM
}

-- moveMessage
pred moveMessage [m: Message, mb: Mailbox] {
  some mb_old: Mailbox - Mail.trash | { 
    -- Precondition: The message must be in some mailbox
    m in mb_old.messages
    
    -- Ensure the target mailbox is not the trash and different from the current mailbox
    mb != Mail.trash
    mb != mb_old

    -- Postcondition: The message is removed from the original mailbox and added to the new one
    m in mb.messages'
    m not in mb_old.messages'

    -- Frame conditions: Other messages and mailboxes remain unchanged
    noStatusChange[Message]
    noPriorityChange[Message]
    noMessageChange[Mailbox - mb_old - mb]
    noUserboxChange
    noTagChange[Message]

    -- Track the operator applied
    Mail.op' = MM
  }
}


-- deleteMessage
pred deleteMessage [m: Message] {

  some mb_old: Mailbox - Mail.trash | { 
    -- Precondition: The message must be in some mailbox (but not already in the trash)
    m in mb_old.messages

    -- Postcondition: The message is moved to the trash mailbox
    m.priority' = Low
    m in Mail.trash.messages'
    m not in mb_old.messages'

    -- Frame conditions: Other messages and mailboxes remain unchanged
    noStatusChange[Message]
    noMessageChange[Mailbox - mb_old - Mail.trash]
    noUserboxChange
    noTagChange[Message]

    -- Track the operator applied
    Mail.op' = DM
  }
}


-- sendMessage
pred sendMessage [m: Message] {
  -- pre-conditions
  -- message must be in the drafts mailbox
  m in Mail.drafts.messages
  m.status = Fresh

  -- post-conditions
  -- message must be moved to the sent mailbox
  moveMessage [m, Mail.sent]

  -- frame-conditions
  -- the status of messages is active
  m'.status = Active 
  noStatusChange [Message - m]

  -- the set of messages in the mailboxes is unchanged except for the sent and drafts mailboxes
  noMessageChange [Mailbox - Mail.drafts - Mail.sent]

  -- the set of user-defined mailboxes is unchanged
  noUserboxChange

  -- the set of tags in the message is unchanged
  noTagChange [m]

  Mail.op' = SM
}

-- getMessage 
pred getMessage [m: Message] {
  -- pre-conditions
  -- message must be External
  m.status = External

  -- post-conditions
  -- status of the message must be set to Active
  m.status = Active
  -- message must go to the inbox mailbox
  m in Mail.inbox.messages'

  -- frame-conditions
  -- the status of messages is unchanged except for the new message
  noStatusChange [Message  - m]

  -- the set of messages in the mailboxes is unchanged
  noMessageChange [Mailbox - Mail.inbox]

  noPriorityChange [Message]

  -- the set of user-defined mailboxes is unchanged
  noUserboxChange

  -- the set of tags in the message is unchanged
  noTagChange [m]

  Mail.op' = GM
}

pred addTag [m: Message, t: Tag] {
  -- pre-conditions
  -- message must not be purged
  m.status != Purged

  -- post-conditions
  -- message will contain the new tag
  m.tags' = m.tags + t

  -- frame-conditions
  noStatusChange [Message]
  noMessageChange [Mailbox]
  noUserboxChange
  noTagChange [Message - m]

  Mail.op' = AT
}

pred removeTag [m: Message, t: Tag] {
  -- pre-conditions
  -- message must contain the tag
  t in m.tags

  -- post-conditions
  -- tag will be removed from the message
  m.tags' = m.tags - t

  -- frame-conditions
  noStatusChange [Message]
  noMessageChange [Mailbox]
  noUserboxChange
  noTagChange [Message - m]

  Mail.op' = RT
}

fun allMessagesWithTag [t: Tag] : set Message {
  { m: Message | t in m.tags }
}

/* Note:
   We assume that the spec implicitly means that the messages are not just
   marked as Purged but are also actually removed from the trash mailbox.
*/
-- emptyTrash
pred emptyTrash {
  -- pre-conditions
  -- the trash mailbox must contain messages
  some Mail.trash.messages

  -- post-conditions
  -- the messages in the trash mailbox must be purged
  all m: Mail.trash.messages | m.status' = Purged
  -- the trash mailbox must be empty
  Mail.trash.messages' = none
  
  -- frame-conditions
  -- the status of messages is unchanged except for the purged messages
  noStatusChange [Message - Mail.trash.messages]
  
  -- the set of messages in the mailboxes is unchanged
  noMessageChange [Mailbox]

  -- the set of user-defined mailboxes is unchanged
  noUserboxChange

  Mail.op' = ET
}


-- createMailbox
pred createMailbox [mb: Mailbox] {
  mb not in Mail.uboxes

  Mail.uboxes' = Mail.uboxes + mb

  noStatusChange[Message]
  noMessageChange[Mailbox - mb]
  
  Mail.op' = CMB
}

-- deleteMailbox
pred deleteMailbox [mb: Mailbox] {
  mb in Mail.uboxes

  Mail.uboxes' = Mail.uboxes - mb

  noStatusChange[Message]
  noMessageChange[Mailbox - mb]

  Mail.op' = DMB
}

-- noOp
pred noOp {
  noStatusChange[Message]
  noMessageChange[Mailbox]
  noUserboxChange[]

  Mail.op' = none 
}

-- Update time operator
pred updateTime [m: Message, t: Time] {
  m.lastModified' = t
}

-- Auto purge messages from trash based on timestamp
pred autoPurgeFromTrash {
  all m: Mail.trash.messages | some t: Time | {
    t.tick - m.lastModified.tick > 30 => m.status' = Purged
  }
}

-- deleteMessage with timestamp update
pred deleteMessage [m: Message, t: Time] {
  some mb_old: Mailbox - Mail.trash | {
    m in mb_old.messages
    m not in mb_old.messages'
    m in Mail.trash.messages'
    updateTime[m, t]
    autoPurgeFromTrash
    noStatusChange[Message - m]
    noMessageChange[Mailbox - mb_old - Mail.trash]
    noUserboxChange
    Mail.op' = DM
  }
}


--------------------------
-- Inital state predicate
--------------------------

pred Init {
  -- There exist no active or purged messages anywhere
  no m: Message | m.status = Active or m.status = Purged

  -- The system mailboxes are all distinct
  all disj mb1, mb2: sboxes | mb1 != mb2

  -- All mailboxes anywhere are empty
  all mb: Mailbox | mb.messages = none

  all m: Message | some m.priority

  -- The set of user-created mailboxes is empty
  Mail.uboxes = none

  -- [Keep this tracking constraint intact]
  -- no operator generates the initial state
  Mail.op = none
}

------------------------
-- Transition predicate
------------------------

pred Trans {
  (some mb: Mailbox | createMailbox [mb])
  or
  (some mb: Mailbox | deleteMailbox [mb])
  or
  (some m: Message, p: Priority | createMessage [m, p])
  or
  (some m: Message, p: Priority | changePriority [m, p])
  or  
  (some m: Message | getMessage [m])
  or
  (some m: Message | sendMessage [m])
  or   
  (some m: Message | deleteMessage [m])
  or 
  (some m: Message | some mb: Mailbox | moveMessage [m, mb])
  or 
  emptyTrash
  or 
  noOp
  or 
  autoPurgeFromTrash
  or
  (some m: Message | some t: Tag | addTag [m, t])
}


----------
-- Traces
----------

-- Restricts the set of traces to all and only the executions of the Mail app

fact System {
  -- traces must satisfy initial state condition and the transition condition
  Init and always Trans
}


run {} for 10

---------------------
-- Sanity check runs
---------------------

pred p1 {
  -- Eventually a message becomes active
  eventually some m: Message | m.status = Active
}
run p1 for 1 but 8 Object

pred p2 {
  -- The inbox contains more than one message at some point
  eventually some disj m1, m2: Message | m1 + m2 in Mail.inbox.messages
}
run p2 for 1 but 8 Object

pred p3 {
  -- The trash mailbox eventually contains messages and
  -- becomes empty some time later
  eventually (some Mail.trash.messages and after no Mail.trash.messages)
}
run p3 for 1 but 8 Object

pred p4 {
  -- Eventually some message in the drafts mailbox (it is already there) moves to the sent mailbox
  eventually some m: Message | m in Mail.drafts.messages and after m in Mail.sent.messages
}
run p4 for 1 but 8 Object

pred p5 {
  -- Eventually there is a user mailbox with messages in it
  eventually some mb: Mailbox | mb in Mail.uboxes and some mb.messages
}
run p5 for 1 but 8 Object 

pred p6 {
  -- Eventually the inbox gets two messages in a row from outside
  eventually #Mail.inbox.messages = #(Mail.inbox.messages') - 1 and after #Mail.inbox.messages' = (#Mail.inbox.messages'') - 1
}
run p6 for 1 but 8 Object

pred p7 {
  -- Eventually some user mailbox gets deleted
  
  eventually some Mail.uboxes - Mail.uboxes' -- there are elements in uboxes that are not inside of the new state
}
run p7 for 1 but 8 Object

pred p8 {
  -- Eventually the inbox has messages
  eventually some Mail.inbox.messages

  -- Every message in the inbox at any point is eventually removed 
  all m: Mail.inbox.messages | eventually m not in Mail.inbox.messages
}
run p8 for 1 but 8 Object

pred p9 {
  -- The trash mail box is emptied of its messages eventually
  eventually no Mail.trash.messages
}
run p9 for 1 but 8 Object

pred p10 {
  -- Eventually an external message arrives and 
  -- after that nothing happens anymore
  
  eventually some m : (Mail.inbox.messages' - Mail.inbox.messages) | m.status = External and after always noOp
}
run p10 for 1 but 8 Object

pred p11 {
  all m: Message | m.status = Purged implies (m.lastModified.tick <= Time.tick - 30)
}

run p11 for 1 but 8 Object



--------------------
-- Valid Properties
--------------------

assert v1 {
--  Every active message is in one of the app's mailboxes
  all m: Message | m.status = Active => some mb: sboxes | m in mb.messages
}
check v1 for 5 but 11 Object

 
assert v2 {
--  Inactive messages are in no mailboxes at all
  all m: Message | m.status != Active => no mb: sboxes | m in mb.messages
}
check v2 for 5 but 11 Object

assert v3 {
  -- Each of the user-created mailboxes differs from the predefined mailboxes
  all mb: Mail.uboxes | mb not in sboxes
}
check v3 for 5 but 11 Object

assert v4 {
  -- Every active message was once external or fresh
  all m: Message | m.status = Active => once (m.status = External or m.status = Fresh)
}

check v4 for 5 but 11 Object

assert v5 {
  -- Every user-created mailbox starts empty (only in the initial state)
  Init implies (all mb: Mail.uboxes | mb.messages = none)
}

check v5 for 5 but 11 Object

assert v6 {
  -- User-created mailboxes stay in the system indefinitely or until they are deleted
  all mb: Mail.uboxes | (mb in Mail.uboxes) until (mb in Mail.trash)
}
check v6 for 5 but 11 Object

assert v7 {
  -- Every sent message is sent from the draft mailbox 
  all m: Message | m in Mail.sent.messages 
    implies once (m in Mail.drafts.messages and after m in Mail.sent.messages)
}
check v7 for 5 but 11 Object

assert v8 {
  -- The app's mailboxes contain only active messages
  all mb: sboxes | all m: mb.messages | m.status = Active
}
check v8 for 5 but 11 Object

assert v9 {
  -- Every received message passes through the inbox
  all m: Message | m.status = Active and once m.status = External
    implies once m in Mail.inbox.messages
}
check v9 for 5 but 11 Object

assert v10 {
  -- A purged message is purged forever
  all m: Message | m.status = Purged implies always m.status = Purged
}
check v10 for 5 but 11 Object

assert v11 {
-- No messages in the system can ever (re)acquire External status
  all m: Message | (m.status = External and eventually m.status != External) => always m.status != External
}
check v11 for 5 but 11 Object

assert v12 {
-- The trash mailbox starts empty and stays so until a message is deleted, if any
  (no Mail.trash.messages) until (some m: Message | m in Mail.trash.messages) or always no Mail.trash.messages
}
check v12 for 5 but 11 Object

assert v13 {
-- To purge an active message one must first delete the message 
-- or delete the mailbox it is in.
  Message.status = Purged => once Message in Mailbox.messages or once Message in Mail.uboxes.messages
}
check v13 for 5 but 11 Object

assert v14 {
-- Every message in the trash mailbox had been previously deleted
  all m: Message | m in Mail.trash.messages => historically m in Mailbox.messages
}
check v14 for 5 but 11 Object

assert v15 {
-- Every message in a user-created mailbox ultimately comes from a system mailbox.
  all m: Message | m in Mail.uboxes.messages => once inSystemMailbox[m]
}
check v15 for 5 but 11 Object

assert v16 {
-- A purged message that was never in the trash mailbox must have been 
-- in a user mailbox that was later deleted
  all m: Message | m.status = Purged and not once m in Mail.trash.messages => some mb: Mail.uboxes | once m in mb.messages and eventually mb not in Mail.uboxes
}
check v16 for 5 but 11 Object

-- Assert v17: Ensure that messages are only purged after staying in the trash for at least 30 ticks
-- This verifies that the auto-purge mechanism respects the time threshold.
assert v17 {
  all m: Message | m.status = Purged implies (m.lastModified.tick <= Time.tick - 30)
}
check v17 for 5 but 11 Object

-- Assert v18: Verify that timestamps never move backwards
-- This assertion is crucial for maintaining the integrity of the timestamp mechanism.
assert v18 {
  all m: Message | m.lastModified.tick' >= m.lastModified.tick
}
check v18 for 5 but 11 Object

-- Assert v19: Ensure that active messages cannot be purged directly without transitioning through trash
-- This enforces a logical flow of status changes that mimic realistic operations within a mail system.
assert v19 {
  all m: Message | m.status = Active implies m.status' != Purged
}
check v19 for 5 but 11 Object

assert v20 {
  all m: Mail.trash.messages | m.priority = Low
}
check v20 for 5 but 11 Object

----------------------
-- Invalid Properties
----------------------

-- It is possible for messages to stay in the inbox indefinitely
-- Negated into:
-- For all messages in the inbox, there is a time when they are removed from the inbox
assert i1 {
  all m: Message | always (m in Mail.inbox.messages => eventually m not in Mail.inbox.messages)
}
check i1 for 5 but 11 Object

-- A message that was removed from the inbox may later reappear there.
-- Negated into:
-- Once a message is removed from the inbox, it never comes back.
assert i2 {
  all m: Message |
    always (
      m in Mail.inbox.messages and after m not in Mail.inbox.messages
      implies
      always m not in Mail.inbox.messages
    )
}
check i2 for 5 but 11 Object

-- A deleted message may go back to the mailbox it was deleted from.
-- Negated into:
-- Once a message is deleted from a mailbox, it never comes back to that mailbox.
assert i3 {
  all m: Message, mb: Mailbox - Mail.trash |
    eventually (
      m in mb.messages and 
      after (m in Mail.trash.messages and m not in mb.messages)
    )
    implies
    always (m not in mb.messages)
}
check i3 for 5 but 11 Object

-- Some external messages may never be received
-- Negated into: Every external message is eventually received (i.e., appears in the inbox).
assert i4 {
  all m: Message | m.status = External => eventually m in Mail.inbox.messages
}
check i4 for 5 but 11 Object


