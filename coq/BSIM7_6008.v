(* BSIM7_6008.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6008) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516775 ops=34113024 p=7 *)
Lemma bsim_6008_00 : halts (TM_from_str "1RB1LB_0LC1RF_0RF0RD_1RE---_1LA0RG_1RE0LF_0RB1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34113040). vm_cast_no_check (eq_refl (Some true)). Qed.
