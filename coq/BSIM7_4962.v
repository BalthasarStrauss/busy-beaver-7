(* BSIM7_4962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=246870921592822 ops=31743159 p=12 *)
Lemma bsim_4962_00 : halts (TM_from_str "1RB1RE_1LC0RB_1LD0LC_1RA1LF_0RF1RA_1LG1RB_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31743175). vm_cast_no_check (eq_refl (Some true)). Qed.
