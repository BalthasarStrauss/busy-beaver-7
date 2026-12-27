(* BSIM7_3006.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3006) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71254832087323 ops=29958575 p=12 *)
Lemma bsim_3006_00 : halts (TM_from_str "1RB1RF_1LC0RA_1RB1LD_0LE---_1LB1LG_1LC0RF_1LF0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29958591). vm_cast_no_check (eq_refl (Some true)). Qed.
