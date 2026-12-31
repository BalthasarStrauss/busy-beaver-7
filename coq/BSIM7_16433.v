(* BSIM7_16433.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16433) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42675227481 ops=21817566 p=12 *)
Lemma bsim_16433_00 : halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_1LE1RE_1LF0RC_---0LG_1RA1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21817582). vm_cast_no_check (eq_refl (Some true)). Qed.
