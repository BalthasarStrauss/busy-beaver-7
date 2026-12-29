(* BSIM7_12073.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12073) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107762903545451 ops=37228090 p=8 *)
Lemma bsim_12073_00 : halts (TM_from_str "1RB0RD_1LC1RE_0LD1LC_1RA0LB_0RG0RF_1RA1LA_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37228106). vm_cast_no_check (eq_refl (Some true)). Qed.
