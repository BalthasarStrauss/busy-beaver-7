(* BSIM7_7027.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7027) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1034045593921 ops=245682071 p=6 *)
Lemma bsim_7027_00 : halts (TM_from_str "1RB0RD_1RC0LB_1LD1RA_0RE1LB_1LA0RF_0RG1RG_1RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 245682087). vm_cast_no_check (eq_refl (Some true)). Qed.
