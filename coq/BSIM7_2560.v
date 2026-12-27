(* BSIM7_2560.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2560) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7846268573786 ops=23817010 p=9 *)
Lemma bsim_2560_00 : halts (TM_from_str "1RB0RF_0LB1RC_1LD0LC_0LE1LC_1LF1LG_1RA0RF_1RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 23817026). vm_cast_no_check (eq_refl (Some true)). Qed.
