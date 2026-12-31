(* BSIM7_18419.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18419) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37987008229822 ops=21017930 p=10 *)
Lemma bsim_18419_00 : halts (TM_from_str "1RB1LF_1LC0RF_1LD0LB_1RE0LC_1LA0RD_1RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21017946). vm_cast_no_check (eq_refl (Some true)). Qed.
