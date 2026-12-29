(* BSIM7_3224.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3224) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39977503117 ops=28086674 p=6 *)
Lemma bsim_3224_00 : halts (TM_from_str "1RB0LG_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB0RG_1RD---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 28086690). vm_cast_no_check (eq_refl (Some true)). Qed.
