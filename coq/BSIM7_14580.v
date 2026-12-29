(* BSIM7_14580.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14580) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66506877471 ops=21212258 p=12 *)
Lemma bsim_14580_00 : halts (TM_from_str "1RB1RB_1LC1LF_0RD1LB_---1RE_0RF1LA_0LB1RG_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
