(* BSIM7_3912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26777527880687 ops=21855861 p=12 *)
Lemma bsim_3912_00 : halts (TM_from_str "1RB0RA_0LC1RA_1LE0RD_1LB0RD_1LF0LG_1LA1LG_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21855877). vm_cast_no_check (eq_refl (Some true)). Qed.
