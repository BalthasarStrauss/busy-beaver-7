(* BSIM7_1041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229353942230923 ops=85516447 p=12 *)
Lemma bsim_1041_00 : halts (TM_from_str "1RB1LF_1LC0RB_1LE1LD_1LB1RG_0RA1LG_1RA0LF_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85516463). vm_cast_no_check (eq_refl (Some true)). Qed.
