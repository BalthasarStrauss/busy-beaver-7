(* BSIM7_14175.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14175) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54243528164 ops=24256449 p=12 *)
Lemma bsim_14175_00 : halts (TM_from_str "1RB0LE_1LB1LC_1RD0LA_1LF0RB_1LG1RD_1RG1LF_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24256465). vm_cast_no_check (eq_refl (Some true)). Qed.
