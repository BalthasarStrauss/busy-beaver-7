(* BSIM7_11622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4657652073499 ops=41119019 p=12 *)
Lemma bsim_11622_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RA0LD_0LB1LG_1RF1LB_0RG---_0RC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41119035). vm_cast_no_check (eq_refl (Some true)). Qed.
