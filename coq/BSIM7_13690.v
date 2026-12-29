(* BSIM7_13690.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13690) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21081048931621 ops=20869110 p=12 *)
Lemma bsim_13690_00 : halts (TM_from_str "1RB1LC_1LC1RF_1RD0LC_1LA1RE_0RA0RB_0RG0RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20869126). vm_cast_no_check (eq_refl (Some true)). Qed.
