(* BSIM7_9950.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9950) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106475817517 ops=43481245 p=8 *)
Lemma bsim_9950_00 : halts (TM_from_str "1RB0RE_0LC0RC_0LD1LB_1LA1LC_1LC1RF_1LG---_1RA1RG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 43481261). vm_cast_no_check (eq_refl (Some true)). Qed.
