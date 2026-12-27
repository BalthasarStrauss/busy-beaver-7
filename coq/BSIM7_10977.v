(* BSIM7_10977.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10977) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93825064938167 ops=46416051 p=10 *)
Lemma bsim_10977_00 : halts (TM_from_str "1RB0RF_1LB0LC_1RD1RG_1LE0RA_1RC0LF_0LE1LF_0RE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 46416067). vm_cast_no_check (eq_refl (Some true)). Qed.
