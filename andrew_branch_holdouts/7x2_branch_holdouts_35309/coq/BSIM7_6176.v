(* BSIM7_6176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37267164905 ops=95588094 p=4 *)
Lemma bsim_6176_00 : halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB1LF_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 95588110). vm_cast_no_check (eq_refl (Some true)). Qed.
