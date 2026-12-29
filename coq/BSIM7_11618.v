(* BSIM7_11618.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11618) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29189693738873 ops=40496489 p=8 *)
Lemma bsim_11618_00 : halts (TM_from_str "1RB1LC_1LC1RG_1RE1LD_0LC1LD_1RF0RA_---1LE_1RC0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496505). vm_cast_no_check (eq_refl (Some true)). Qed.
