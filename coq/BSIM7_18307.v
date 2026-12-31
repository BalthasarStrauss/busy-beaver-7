(* BSIM7_18307.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18307) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=66802886083575 ops=22612020 p=6 *)
Lemma bsim_18307_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LC0LD_1LE---_1RB1LB_1RG0LC_0RB1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 22612036). vm_cast_no_check (eq_refl (Some true)). Qed.
