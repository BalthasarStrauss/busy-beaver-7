(* BSIM7_11918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48494467139775 ops=35172423 p=12 *)
Lemma bsim_11918_00 : halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LF1LE_1LD0LC_1LG1LF_0LA0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35172439). vm_cast_no_check (eq_refl (Some true)). Qed.
