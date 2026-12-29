(* BSIM7_1039.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1039) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=254504611526078 ops=71540971 p=12 *)
Lemma bsim_1039_00 : halts (TM_from_str "1RB1RF_0RC0LC_1LD1RA_1LE0LD_1RC0RB_0RA1RG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 71540987). vm_cast_no_check (eq_refl (Some true)). Qed.
