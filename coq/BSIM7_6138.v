(* BSIM7_6138.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6138) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54195202007 ops=27228234 p=12 *)
Lemma bsim_6138_00 : halts (TM_from_str "1RB0RB_1LC0LD_0RB0LB_1RE1LF_0RA1RG_1LD0RA_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27228250). vm_cast_no_check (eq_refl (Some true)). Qed.
