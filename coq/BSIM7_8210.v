(* BSIM7_8210.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8210) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=145169996841759 ops=38406138 p=12 *)
Lemma bsim_8210_00 : halts (TM_from_str "1RB0LC_0LA1LB_1LD1LA_1RE0LB_0RF1RD_0RG1RD_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38406154). vm_cast_no_check (eq_refl (Some true)). Qed.
