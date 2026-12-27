(* BSIM7_3747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=76148044074 ops=30903537 p=12 *)
Lemma bsim_3747_00 : halts (TM_from_str "1RB1LE_1LC1RF_1RD1LB_1LA1RD_---1LF_0RB0LG_0LC1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30903553). vm_cast_no_check (eq_refl (Some true)). Qed.
