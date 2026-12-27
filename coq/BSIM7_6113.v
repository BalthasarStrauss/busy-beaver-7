(* BSIM7_6113.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6113) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=477444736776 ops=23717748 p=12 *)
Lemma bsim_6113_00 : halts (TM_from_str "1RB0LA_1LC1LB_0LA0LD_1LE0RG_0RF0LB_---1RG_1RD0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23717764). vm_cast_no_check (eq_refl (Some true)). Qed.
