(* BSIM7_13629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34618217547194 ops=22249608 p=8 *)
Lemma bsim_13629_00 : halts (TM_from_str "1RB---_1LC0LB_1RG0LD_0LE1RF_1RF1LB_1RG1RA_1RD0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22249624). vm_cast_no_check (eq_refl (Some true)). Qed.
