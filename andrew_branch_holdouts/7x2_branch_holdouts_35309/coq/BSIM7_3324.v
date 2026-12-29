(* BSIM7_3324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703344625827 ops=29422097 p=12 *)
Lemma bsim_3324_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1RE0LG_1RF1LE_1RE0LC_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29422113). vm_cast_no_check (eq_refl (Some true)). Qed.
