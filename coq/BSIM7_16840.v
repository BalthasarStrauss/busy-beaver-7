(* BSIM7_16840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14619038210338 ops=23107587 p=7 *)
Lemma bsim_16840_00 : halts (TM_from_str "1RB1RC_1RC0LB_1RD1RG_1LE0RF_0RA1LB_0RD1RE_---1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 23107603). vm_cast_no_check (eq_refl (Some true)). Qed.
