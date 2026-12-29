(* BSIM7_1538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=229061776968 ops=2882534 p=12 *)
Lemma bsim_1538_00 : halts (TM_from_str "1RB0RF_1LC1LB_0LD0LB_1RE0LF_1RA---_1RG1LE_0RD0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2882550). vm_cast_no_check (eq_refl (Some true)). Qed.
