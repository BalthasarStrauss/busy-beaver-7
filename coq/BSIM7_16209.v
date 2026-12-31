(* BSIM7_16209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39243814771 ops=20877418 p=12 *)
Lemma bsim_16209_00 : halts (TM_from_str "1RB0RG_0LC1RA_---1LD_1LE1LF_0RF1LB_0LD1RA_1RD1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20877434). vm_cast_no_check (eq_refl (Some true)). Qed.
