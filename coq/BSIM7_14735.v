(* BSIM7_14735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36364590986744 ops=25857350 p=12 *)
Lemma bsim_14735_00 : halts (TM_from_str "1RB0RA_1RC0RA_1LD0RE_1RB1LE_1LG0LF_0LB---_0LC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25857366). vm_cast_no_check (eq_refl (Some true)). Qed.
