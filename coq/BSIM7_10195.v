(* BSIM7_10195.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10195) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15711726613829 ops=42464231 p=12 *)
Lemma bsim_10195_00 : halts (TM_from_str "1RB1RF_1LC0RA_0LD0LB_1LE1LB_1LF1RG_1RB---_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42464247). vm_cast_no_check (eq_refl (Some true)). Qed.
