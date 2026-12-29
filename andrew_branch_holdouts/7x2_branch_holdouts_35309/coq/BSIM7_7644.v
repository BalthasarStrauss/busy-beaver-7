(* BSIM7_7644.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7644) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24579369217 ops=445984827 p=12 *)
Lemma bsim_7644_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD1RF_1LE0RF_1LA1RC_1LE1RA_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 445984843). vm_cast_no_check (eq_refl (Some true)). Qed.
