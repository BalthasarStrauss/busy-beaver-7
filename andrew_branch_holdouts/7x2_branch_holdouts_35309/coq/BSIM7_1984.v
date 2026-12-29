(* BSIM7_1984.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1984) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=271727567947 ops=8016553 p=8 *)
Lemma bsim_1984_00 : halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_0LE0LC_0LA1LF_0RD---_1RA1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 8016569). vm_cast_no_check (eq_refl (Some true)). Qed.
