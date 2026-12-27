(* BSIM7_8864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=440810505265862 ops=40836696 p=12 *)
Lemma bsim_8864_00 : halts (TM_from_str "1RB0RG_0LC0RA_1LF1LD_1LE---_1RE0LB_1RG1LF_0RC0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40836712). vm_cast_no_check (eq_refl (Some true)). Qed.
