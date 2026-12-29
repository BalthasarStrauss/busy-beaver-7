(* BSIM7_11544.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11544) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79652964012616 ops=28697560 p=10 *)
Lemma bsim_11544_00 : halts (TM_from_str "1RB1LD_1RC0RG_1RD0RF_1RE0LD_1LA0RA_1LD1RC_---1RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 28697576). vm_cast_no_check (eq_refl (Some true)). Qed.
