(* BSIM7_9290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49785256550060 ops=41699304 p=6 *)
Lemma bsim_9290_00 : halts (TM_from_str "1RB0RD_1LC0LB_1LD1LB_1RE0RA_1RA1RF_---1RG_1LE1RA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 41699320). vm_cast_no_check (eq_refl (Some true)). Qed.
