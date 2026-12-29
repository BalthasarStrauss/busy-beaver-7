(* BSIM7_11994.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11994) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48810120525 ops=27128720 p=6 *)
Lemma bsim_11994_00 : halts (TM_from_str "1RB0LC_1LC0RD_1LA1LB_1RE0RC_---1RF_1RG0RG_0RA1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27128736). vm_cast_no_check (eq_refl (Some true)). Qed.
