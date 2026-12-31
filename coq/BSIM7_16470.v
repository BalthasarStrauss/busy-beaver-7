(* BSIM7_16470.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16470) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39921223951 ops=21212238 p=12 *)
Lemma bsim_16470_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_0RF0RA_0LB1RG_1RD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212254). vm_cast_no_check (eq_refl (Some true)). Qed.
