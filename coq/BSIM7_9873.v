(* BSIM7_9873.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9873) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71012308860341 ops=43227517 p=12 *)
Lemma bsim_9873_00 : halts (TM_from_str "1RB1RD_1RC1LF_0LD0RG_0RE1LD_1RE0LF_0LD0RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43227533). vm_cast_no_check (eq_refl (Some true)). Qed.
