(* BSIM7_7526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140669163215731 ops=23614515 p=8 *)
Lemma bsim_7526_00 : halts (TM_from_str "1RB1LG_0RC0LA_0RD1RD_1LE1RC_1LC0LF_---1LA_0LC1LA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23614531). vm_cast_no_check (eq_refl (Some true)). Qed.
