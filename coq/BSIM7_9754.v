(* BSIM7_9754.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9754) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177690125324393 ops=42816878 p=12 *)
Lemma bsim_9754_00 : halts (TM_from_str "1RB0LB_1LC---_1RG1LD_1LE0LD_0LF0LA_1LC0RG_1RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42816894). vm_cast_no_check (eq_refl (Some true)). Qed.
