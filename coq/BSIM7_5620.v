(* BSIM7_5620.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5620) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=717121963548 ops=31952294 p=6 *)
Lemma bsim_5620_00 : halts (TM_from_str "1RB1RB_1LC0RD_1RG1LD_1RE1LG_---0RF_1RA1LD_0LC0LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 31952310). vm_cast_no_check (eq_refl (Some true)). Qed.
