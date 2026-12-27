(* BSIM7_5413.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5413) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55885776849 ops=28326246 p=12 *)
Lemma bsim_5413_00 : halts (TM_from_str "1RB1LG_0RC1LF_1RD0RA_1LE1LD_0RF0LB_---1RC_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326262). vm_cast_no_check (eq_refl (Some true)). Qed.
