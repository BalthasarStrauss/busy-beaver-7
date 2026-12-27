(* BSIM7_8286.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8286) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225477768792 ops=38962047 p=8 *)
Lemma bsim_8286_00 : halts (TM_from_str "1RB0RG_1LB0LC_1LD1LF_1RE0RF_---0RA_1RE1LC_0RE0RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38962063). vm_cast_no_check (eq_refl (Some true)). Qed.
