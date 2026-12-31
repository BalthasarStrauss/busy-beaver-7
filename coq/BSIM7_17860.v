(* BSIM7_17860.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17860) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54123520548 ops=24994917 p=12 *)
Lemma bsim_17860_00 : halts (TM_from_str "1RB0RG_1RC0RA_1RD1LC_0LE1RE_0RC0LF_1LA1LE_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24994933). vm_cast_no_check (eq_refl (Some true)). Qed.
