(* BSIM7_3235.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3235) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51123670856 ops=27632531 p=12 *)
Lemma bsim_3235_00 : halts (TM_from_str "1RB0LE_1LC1LA_1RE0RD_---1LB_1LF1RF_1RG0LB_0RE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27632547). vm_cast_no_check (eq_refl (Some true)). Qed.
