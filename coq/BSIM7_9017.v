(* BSIM7_9017.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9017) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106459040139 ops=41384088 p=8 *)
Lemma bsim_9017_00 : halts (TM_from_str "1RB0RF_0LC0RG_1LD1LB_1RE0RE_1RA0LF_1LC1RD_---1LB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 41384104). vm_cast_no_check (eq_refl (Some true)). Qed.
