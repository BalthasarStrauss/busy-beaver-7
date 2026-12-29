(* BSIM7_13611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39243814771 ops=20877418 p=12 *)
Lemma bsim_13611_00 : halts (TM_from_str "1RB0RF_0LC1RA_---1LD_1LE1LG_0RB1LB_1RD1LG_0LD1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20877434). vm_cast_no_check (eq_refl (Some true)). Qed.
