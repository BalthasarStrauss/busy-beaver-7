(* BSIM7_12461.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12461) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49597257912046 ops=24636504 p=12 *)
Lemma bsim_12461_00 : halts (TM_from_str "1RB0LC_0LC---_1LF1LD_1RE0RG_0RC0RE_1LG1LC_0LA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24636520). vm_cast_no_check (eq_refl (Some true)). Qed.
