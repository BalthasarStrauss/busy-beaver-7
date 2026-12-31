(* BSIM7_17662.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17662) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79448816719013 ops=24392619 p=12 *)
Lemma bsim_17662_00 : halts (TM_from_str "1RB0LD_1LC1LD_1RE1LA_1RG0LB_1LC0RF_1RE0RF_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24392635). vm_cast_no_check (eq_refl (Some true)). Qed.
