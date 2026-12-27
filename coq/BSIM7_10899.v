(* BSIM7_10899.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10899) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66306909661288 ops=45929850 p=12 *)
Lemma bsim_10899_00 : halts (TM_from_str "1RB1LF_1LC1RE_0RC1LD_1LA0LG_1RG1RA_---0RB_1LD1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45929866). vm_cast_no_check (eq_refl (Some true)). Qed.
