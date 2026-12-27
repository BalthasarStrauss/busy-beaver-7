(* BSIM7_5952.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5952) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117432901191488 ops=25709193 p=7 *)
Lemma bsim_5952_00 : halts (TM_from_str "1RB1LC_0RC1LE_1LD0RB_0LE0LG_0LA1RF_0LB0LC_0LC---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 25709209). vm_cast_no_check (eq_refl (Some true)). Qed.
