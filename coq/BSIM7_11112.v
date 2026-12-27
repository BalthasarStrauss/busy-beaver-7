(* BSIM7_11112.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11112) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99590710637613 ops=34342108 p=7 *)
Lemma bsim_11112_00 : halts (TM_from_str "1RB0LA_1LC0RG_0RD0RD_1RB1LE_1LF---_0LC1RA_0RF1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
