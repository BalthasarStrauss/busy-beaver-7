(* BSIM7_5398.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5398) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10768237921617 ops=26617704 p=8 *)
Lemma bsim_5398_00 : halts (TM_from_str "1RB0LE_1RC0RG_1RD1RF_0LE0LA_0LA1LE_0RA1RC_---0RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26617720). vm_cast_no_check (eq_refl (Some true)). Qed.
