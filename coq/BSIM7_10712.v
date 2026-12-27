(* BSIM7_10712.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10712) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=119554497670092 ops=44878172 p=12 *)
Lemma bsim_10712_00 : halts (TM_from_str "1RB1RE_1LC0LF_1LD1LC_1RE0LB_0RA0LA_---1LG_1RA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44878188). vm_cast_no_check (eq_refl (Some true)). Qed.
