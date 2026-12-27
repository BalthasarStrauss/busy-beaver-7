(* BSIM7_3045.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3045) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37578889250 ops=34832790 p=8 *)
Lemma bsim_3045_00 : halts (TM_from_str "1RB0RD_0RC1LE_1RD---_1RE0RF_1LF0RG_0LB0LE_1RA0RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 34832806). vm_cast_no_check (eq_refl (Some true)). Qed.
