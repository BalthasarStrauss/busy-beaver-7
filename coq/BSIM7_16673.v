(* BSIM7_16673.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16673) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27943522262 ops=20688756 p=12 *)
Lemma bsim_16673_00 : halts (TM_from_str "1RB0RF_1LC1LB_1RE1LD_1LA0LB_---1RA_1RE0RG_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20688772). vm_cast_no_check (eq_refl (Some true)). Qed.
