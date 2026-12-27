(* BSIM7_10844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28661188553 ops=45568220 p=12 *)
Lemma bsim_10844_00 : halts (TM_from_str "1RB1LC_1LA1RF_1LD0RG_1RE0LB_0RB1RE_1LA---_0LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45568236). vm_cast_no_check (eq_refl (Some true)). Qed.
