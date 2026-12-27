(* BSIM7_2608.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2608) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34546475426807 ops=29582960 p=12 *)
Lemma bsim_2608_00 : halts (TM_from_str "1RB1RG_1LC0RC_1RE0LD_1LB1LC_---1RF_0LC1LG_0RG0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29582976). vm_cast_no_check (eq_refl (Some true)). Qed.
