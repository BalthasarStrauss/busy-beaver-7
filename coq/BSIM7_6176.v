(* BSIM7_6176.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6176) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51151244556 ops=33066569 p=9 *)
Lemma bsim_6176_00 : halts (TM_from_str "1RB0RA_1RC0LC_1LD1LF_1RE1LB_0RG1RD_0LB1RA_---1RD") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33066585). vm_cast_no_check (eq_refl (Some true)). Qed.
