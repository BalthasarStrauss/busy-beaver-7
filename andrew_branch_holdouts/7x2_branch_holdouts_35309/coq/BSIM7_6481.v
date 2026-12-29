(* BSIM7_6481.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6481) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18038940515 ops=137794667 p=6 *)
Lemma bsim_6481_00 : halts (TM_from_str "1RB0RD_1RC1LD_1LD0RF_1RA1LE_1RG1LB_1RG1RD_---0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 137794683). vm_cast_no_check (eq_refl (Some true)). Qed.
