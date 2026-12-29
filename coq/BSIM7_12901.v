(* BSIM7_12901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737622574072 ops=37815287 p=12 *)
Lemma bsim_12901_00 : halts (TM_from_str "1RB---_0RC1RC_1RD1RB_1LE1RA_0LF1LE_1LA0LG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37815303). vm_cast_no_check (eq_refl (Some true)). Qed.
