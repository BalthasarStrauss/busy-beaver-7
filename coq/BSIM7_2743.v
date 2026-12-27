(* BSIM7_2743.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2743) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48785249210638 ops=29618584 p=12 *)
Lemma bsim_2743_00 : halts (TM_from_str "1RB0RC_0RC1RF_1LD1LC_0LE0LA_1LA0LB_1RB0RG_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29618600). vm_cast_no_check (eq_refl (Some true)). Qed.
