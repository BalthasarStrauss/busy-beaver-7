(* BSIM7_10120.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10120) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=58773899769176 ops=29471573 p=12 *)
Lemma bsim_10120_00 : halts (TM_from_str "1RB1LF_1LC0RB_0RD0LD_1LE1RB_1RB0LA_1LG---_1RC0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
