(* BSIM7_4047.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4047) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115290300836390 ops=24315933 p=12 *)
Lemma bsim_4047_00 : halts (TM_from_str "1RB1LF_0RC0LC_1RD1RE_1LB1RA_0RF---_1LG0LF_1RD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24315949). vm_cast_no_check (eq_refl (Some true)). Qed.
