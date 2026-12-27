(* BSIM7_2699.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2699) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76593256150461 ops=24434813 p=12 *)
Lemma bsim_2699_00 : halts (TM_from_str "1RB1LD_1LB0RC_1RD1LA_1RE0LD_1RF1RG_1LA0RG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24434829). vm_cast_no_check (eq_refl (Some true)). Qed.
