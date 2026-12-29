(* BSIM7_3416.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3416) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62152694217882 ops=30682374 p=12 *)
Lemma bsim_3416_00 : halts (TM_from_str "1RB0LA_0RC0RG_0LD1LC_1LA0RE_1RF1RA_1RD0LG_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30682390). vm_cast_no_check (eq_refl (Some true)). Qed.
