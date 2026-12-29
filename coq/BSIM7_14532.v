(* BSIM7_14532.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14532) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35840719289 ops=24836481 p=5 *)
Lemma bsim_14532_00 : halts (TM_from_str "1RB1RE_0RC1RB_0RD0RF_1LD1LA_0LF0LD_1RG0LF_0RA---") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 24836497). vm_cast_no_check (eq_refl (Some true)). Qed.
