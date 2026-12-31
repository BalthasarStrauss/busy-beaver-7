(* BSIM7_16918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43534301044 ops=22241420 p=12 *)
Lemma bsim_16918_00 : halts (TM_from_str "1RB1LC_1RC1RA_0LD1RG_1LG0LE_1RF1LE_---0LA_0RB1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22241436). vm_cast_no_check (eq_refl (Some true)). Qed.
