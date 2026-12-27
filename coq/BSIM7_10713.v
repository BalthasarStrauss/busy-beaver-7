(* BSIM7_10713.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10713) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119554497670242 ops=44878182 p=12 *)
Lemma bsim_10713_00 : halts (TM_from_str "1RB1RE_1LC0LF_1LD1LC_1LE0LB_0RA0LA_---1LG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44878198). vm_cast_no_check (eq_refl (Some true)). Qed.
