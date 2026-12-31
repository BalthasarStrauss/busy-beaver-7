(* BSIM7_17455.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17455) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=164671241748089 ops=20306528 p=12 *)
Lemma bsim_17455_00 : halts (TM_from_str "1RB0LD_0LC0RG_0RA1LC_1LE1LB_1LF1LE_0RD1LA_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20306544). vm_cast_no_check (eq_refl (Some true)). Qed.
