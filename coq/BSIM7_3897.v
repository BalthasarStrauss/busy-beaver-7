(* BSIM7_3897.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3897) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35883314144518 ops=20998176 p=10 *)
Lemma bsim_3897_00 : halts (TM_from_str "1RB0RA_1RC0RF_0LD1LC_1LE1LC_1LA0LG_0LE1RA_1LD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20998192). vm_cast_no_check (eq_refl (Some true)). Qed.
