(* BSIM7_13471.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13471) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7798257743121 ops=20212829 p=10 *)
Lemma bsim_13471_00 : halts (TM_from_str "1RB---_1LC1RG_1RE0RD_0RG0LB_0RA1LF_0LE1LF_0RC0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20212845). vm_cast_no_check (eq_refl (Some true)). Qed.
