(* BSIM7_6152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37523104168 ops=93949616 p=4 *)
Lemma bsim_6152_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LC1LD_1LA1LB_0RF1LG_1RA---_0LD1LF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 93949632). vm_cast_no_check (eq_refl (Some true)). Qed.
