(* BSIM7_16182.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16182) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134730858688101 ops=20760785 p=12 *)
Lemma bsim_16182_00 : halts (TM_from_str "1RB0LA_0RC0LD_1LA0RG_1RE1RD_0RF1RC_0LC1RF_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20760801). vm_cast_no_check (eq_refl (Some true)). Qed.
