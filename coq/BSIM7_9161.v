(* BSIM7_9161.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9161) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119152953813383 ops=31736773 p=12 *)
Lemma bsim_9161_00 : halts (TM_from_str "1RB---_0LC0LG_1LD0RB_1RE0RB_0RG1RF_0RD0RE_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31736789). vm_cast_no_check (eq_refl (Some true)). Qed.
