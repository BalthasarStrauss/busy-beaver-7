(* BSIM7_6815.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6815) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30786382206358 ops=23208017 p=10 *)
Lemma bsim_6815_00 : halts (TM_from_str "1RB1RA_1RC0RE_1LD0RC_1LG0LA_1RF0RA_1LD---_0LE0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23208033). vm_cast_no_check (eq_refl (Some true)). Qed.
