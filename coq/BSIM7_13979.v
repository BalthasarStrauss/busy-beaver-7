(* BSIM7_13979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468437480047 ops=22844492 p=12 *)
Lemma bsim_13979_00 : halts (TM_from_str "1RB1RD_1LC---_1RC0RA_1RE0LG_1LF0RC_0RC1LG_0LF0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22844508). vm_cast_no_check (eq_refl (Some true)). Qed.
