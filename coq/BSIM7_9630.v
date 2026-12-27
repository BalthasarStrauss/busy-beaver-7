(* BSIM7_9630.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9630) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=98463758304555 ops=25835264 p=12 *)
Lemma bsim_9630_00 : halts (TM_from_str "1RB1RD_1LC1LB_1RF0LD_1RE1RG_0LB---_0RA1LF_0RC0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25835280). vm_cast_no_check (eq_refl (Some true)). Qed.
