(* BSIM7_4547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15176447642978 ops=24679035 p=10 *)
Lemma bsim_4547_00 : halts (TM_from_str "1RB1RA_1RC0RG_0RD1LF_1RE---_1LF0LF_0LC1RG_0RA0RE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24679051). vm_cast_no_check (eq_refl (Some true)). Qed.
