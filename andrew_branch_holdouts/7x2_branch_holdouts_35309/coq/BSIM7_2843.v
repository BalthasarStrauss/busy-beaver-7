(* BSIM7_2843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38843904380 ops=25078817 p=12 *)
Lemma bsim_2843_00 : halts (TM_from_str "1RB0LF_1RC1RA_1LD---_1RE1LD_1RG0RB_1LE1LA_0LC0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25078833). vm_cast_no_check (eq_refl (Some true)). Qed.
