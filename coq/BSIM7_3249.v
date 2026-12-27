(* BSIM7_3249.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3249) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66703362888312 ops=30943966 p=12 *)
Lemma bsim_3249_00 : halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LF1RB_1RG1LF_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30943982). vm_cast_no_check (eq_refl (Some true)). Qed.
