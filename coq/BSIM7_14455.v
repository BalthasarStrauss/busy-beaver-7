(* BSIM7_14455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51121581867327 ops=23846530 p=12 *)
Lemma bsim_14455_00 : halts (TM_from_str "1RB0LA_0LC0RC_0RD1LA_1LE1RG_0LF---_1LA0LD_1LC0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23846546). vm_cast_no_check (eq_refl (Some true)). Qed.
