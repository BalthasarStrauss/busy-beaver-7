(* BSIM7_3110.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3110) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131764770316692 ops=37294846 p=12 *)
Lemma bsim_3110_00 : halts (TM_from_str "1RB0LF_1RC1LB_0RD1LG_1RE1LA_0RF0RE_1LC1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37294862). vm_cast_no_check (eq_refl (Some true)). Qed.
