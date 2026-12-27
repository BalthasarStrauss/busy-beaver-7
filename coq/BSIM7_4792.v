(* BSIM7_4792.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4792) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33544915926310 ops=25254537 p=12 *)
Lemma bsim_4792_00 : halts (TM_from_str "1RB0RD_1LC1RA_0RD1LC_0RA0LE_1LF1LE_0LD0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25254553). vm_cast_no_check (eq_refl (Some true)). Qed.
