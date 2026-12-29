(* BSIM7_14055.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14055) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5922455003768 ops=21697533 p=10 *)
Lemma bsim_14055_00 : halts (TM_from_str "1RB0LG_1LC0RF_0LE1LD_0LC---_1LA1LC_1RG1RB_1LB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21697549). vm_cast_no_check (eq_refl (Some true)). Qed.
