(* BSIM7_5089.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5089) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136244946320417 ops=21404751 p=12 *)
Lemma bsim_5089_00 : halts (TM_from_str "1RB0RG_0RC0RA_1LD0LF_1LE0RB_1LA1LB_1LG---_0LE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21404767). vm_cast_no_check (eq_refl (Some true)). Qed.
