(* BSIM7_3317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586142842283 ops=29422097 p=12 *)
Lemma bsim_3317_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA0LG_1LF0LC_1RE0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422113). vm_cast_no_check (eq_refl (Some true)). Qed.
