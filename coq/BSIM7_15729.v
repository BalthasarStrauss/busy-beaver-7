(* BSIM7_15729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24645860938 ops=27243951 p=8 *)
Lemma bsim_15729_00 : halts (TM_from_str "1RB1RG_1RC0RF_0LD1RG_0RB1RE_1LF---_1LG0LF_0RA1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 27243967). vm_cast_no_check (eq_refl (Some true)). Qed.
