(* BSIM7_6252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140477327702771 ops=38059051 p=12 *)
Lemma bsim_6252_00 : halts (TM_from_str "1RB1LF_1LC---_1RD0LC_1RE0LD_0RG0RF_1RC1LD_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38059067). vm_cast_no_check (eq_refl (Some true)). Qed.
