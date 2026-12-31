(* BSIM7_16263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33438694270906 ops=21082872 p=12 *)
Lemma bsim_16263_00 : halts (TM_from_str "1RB1LC_0LC1LF_1LE0RD_1LB---_0LF0LA_1LG1RG_1RB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21082888). vm_cast_no_check (eq_refl (Some true)). Qed.
