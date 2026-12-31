(* BSIM7_16880.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16880) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7780637926627 ops=23244223 p=12 *)
Lemma bsim_16880_00 : halts (TM_from_str "1RB1RF_1LC1LF_---0LD_1LE0LG_0RB1LC_1RA0RF_1LG0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23244239). vm_cast_no_check (eq_refl (Some true)). Qed.
