(* BSIM7_5263.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5263) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773896639334 ops=29471573 p=12 *)
Lemma bsim_5263_00 : halts (TM_from_str "1RB0RA_0LC0RA_1LF0RD_1LE---_0LC0LD_1RB0LG_0RG1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
