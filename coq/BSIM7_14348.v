(* BSIM7_14348.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14348) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53899857830358 ops=23453880 p=12 *)
Lemma bsim_14348_00 : halts (TM_from_str "1RB0LG_1LC0RF_1RD0LB_---1LE_1RG1RC_1RE0RG_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23453896). vm_cast_no_check (eq_refl (Some true)). Qed.
