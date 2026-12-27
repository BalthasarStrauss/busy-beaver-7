(* BSIM7_7220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37986999513102 ops=21017930 p=10 *)
Lemma bsim_7220_00 : halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_1RE0LC_1LA0RD_1RG---_0RB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21017946). vm_cast_no_check (eq_refl (Some true)). Qed.
