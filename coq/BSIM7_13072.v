(* BSIM7_13072.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13072) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96358344170771 ops=34448138 p=12 *)
Lemma bsim_13072_00 : halts (TM_from_str "1RB1LC_1LC0RB_0LG1RD_---1LE_1RF0LE_0LD0RA_0LF1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34448154). vm_cast_no_check (eq_refl (Some true)). Qed.
