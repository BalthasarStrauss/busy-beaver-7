(* BSIM7_3254.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3254) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43904779507196 ops=32280259 p=10 *)
Lemma bsim_3254_00 : halts (TM_from_str "1RB0RG_1RC0LC_1RD0RA_1LE0RE_0RF0LE_0LD1LB_0RF---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 32280275). vm_cast_no_check (eq_refl (Some true)). Qed.
