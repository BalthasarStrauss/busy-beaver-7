(* BSIM7_5204.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5204) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=188163011277 ops=21577507 p=7 *)
Lemma bsim_5204_00 : halts (TM_from_str "1RB---_1RC0LF_1LD0RA_1RE0RD_0RC0RF_0LG1LF_1LB0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21577523). vm_cast_no_check (eq_refl (Some true)). Qed.
