(* BSIM7_5452.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5452) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33155715243 ops=33735996 p=6 *)
Lemma bsim_5452_00 : halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1RB1LC_0LC0LA_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 33736012). vm_cast_no_check (eq_refl (Some true)). Qed.
