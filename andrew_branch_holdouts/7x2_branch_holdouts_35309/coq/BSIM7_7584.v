(* BSIM7_7584.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7584) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888019169416 ops=396015786 p=12 *)
Lemma bsim_7584_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1LA_0RA1LG_1LF0LC_1RE1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015802). vm_cast_no_check (eq_refl (Some true)). Qed.
