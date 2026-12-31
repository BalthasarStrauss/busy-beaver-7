(* BSIM7_17388.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17388) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52828567931 ops=20670017 p=12 *)
Lemma bsim_17388_00 : halts (TM_from_str "1RB1LB_1RC1LD_0LD1RE_1LB1LC_1RG0RF_1RD1RB_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20670033). vm_cast_no_check (eq_refl (Some true)). Qed.
