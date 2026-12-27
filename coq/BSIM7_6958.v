(* BSIM7_6958.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6958) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31622681749450 ops=23646353 p=12 *)
Lemma bsim_6958_00 : halts (TM_from_str "1RB---_1LC1LC_1LE1RD_0LD0RC_1LF1LB_1LG0RD_0LA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23646369). vm_cast_no_check (eq_refl (Some true)). Qed.
