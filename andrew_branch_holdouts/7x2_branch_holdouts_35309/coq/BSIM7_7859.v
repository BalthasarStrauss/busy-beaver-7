(* BSIM7_7859.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7859) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=94534770385 ops=558184316 p=12 *)
Lemma bsim_7859_00 : halts (TM_from_str "1RB---_0LC1LG_1RA1LD_1LE0LD_1RF0RC_1LD1RG_1RE0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 558184332). vm_cast_no_check (eq_refl (Some true)). Qed.
