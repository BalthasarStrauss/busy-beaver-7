(* BSIM7_6059.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6059) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80196925932796 ops=37420586 p=9 *)
Lemma bsim_6059_00 : halts (TM_from_str "1RB0RA_0RC1RF_1RD0LF_1RE0RG_1LB0LE_1RA1LE_1RA---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 37420602). vm_cast_no_check (eq_refl (Some true)). Qed.
