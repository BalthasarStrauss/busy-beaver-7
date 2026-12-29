(* BSIM7_13191.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13191) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172493419548 ops=29986299 p=8 *)
Lemma bsim_13191_00 : halts (TM_from_str "1RB0RF_0RC0LC_1LA1LD_1RE0LD_1LB0RA_0RG---_0LD0RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29986315). vm_cast_no_check (eq_refl (Some true)). Qed.
