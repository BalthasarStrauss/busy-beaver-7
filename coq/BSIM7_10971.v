(* BSIM7_10971.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10971) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429409462825 ops=46401232 p=12 *)
Lemma bsim_10971_00 : halts (TM_from_str "1RB1RB_0RC1LG_1RD0LE_0RE1RC_1LF0LA_0LB---_0LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401248). vm_cast_no_check (eq_refl (Some true)). Qed.
