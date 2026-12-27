(* BSIM7_2629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35115669679764 ops=32556299 p=12 *)
Lemma bsim_2629_00 : halts (TM_from_str "1RB1RE_1LC0LA_0LF1LD_1LA1LC_1RA0LF_---1LG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32556315). vm_cast_no_check (eq_refl (Some true)). Qed.
