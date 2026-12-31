(* BSIM7_18258.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18258) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68932691888901 ops=22345023 p=9 *)
Lemma bsim_18258_00 : halts (TM_from_str "1RB0RF_0RC---_1RD0RA_1RE1RA_1LF1RF_1RC0LG_1LE0LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 22345039). vm_cast_no_check (eq_refl (Some true)). Qed.
