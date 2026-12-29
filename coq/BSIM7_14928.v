(* BSIM7_14928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37321836114971 ops=20720820 p=12 *)
Lemma bsim_14928_00 : halts (TM_from_str "1RB0LA_0LC1RD_0LG1LA_0RE0RG_1LB1RF_0RC1RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20720836). vm_cast_no_check (eq_refl (Some true)). Qed.
