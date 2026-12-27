(* BSIM7_9184.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9184) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57708964252692 ops=35666302 p=12 *)
Lemma bsim_9184_00 : halts (TM_from_str "1RB0RF_1LB1LC_0RD1LF_0RE1RD_1RA1RG_1LC0LF_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666318). vm_cast_no_check (eq_refl (Some true)). Qed.
