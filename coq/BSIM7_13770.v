(* BSIM7_13770.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13770) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19132195697 ops=21639074 p=6 *)
Lemma bsim_13770_00 : halts (TM_from_str "1RB0LG_1LC0RC_1RF1LD_1LE0LC_1LA0LB_1RA1RE_---1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 21639090). vm_cast_no_check (eq_refl (Some true)). Qed.
