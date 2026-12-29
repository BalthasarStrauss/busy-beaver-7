(* BSIM7_11512.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11512) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88472773741 ops=23413258 p=12 *)
Lemma bsim_11512_00 : halts (TM_from_str "1RB1RE_0LC1LB_1LE0RD_1RC0RG_1RA0LF_1LD0RB_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23413274). vm_cast_no_check (eq_refl (Some true)). Qed.
