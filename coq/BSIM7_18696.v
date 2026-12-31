(* BSIM7_18696.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18696) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53914101993 ops=24262924 p=12 *)
Lemma bsim_18696_00 : halts (TM_from_str "1RB0LB_1RC1RD_1LD0RA_0RE0LA_1RF1RD_1LG0RA_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24262940). vm_cast_no_check (eq_refl (Some true)). Qed.
