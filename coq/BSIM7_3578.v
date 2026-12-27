(* BSIM7_3578.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3578) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57708964252691 ops=35666284 p=12 *)
Lemma bsim_3578_00 : halts (TM_from_str "1RB1RA_1RC0RB_0LD1RB_0LE1LD_1LF0LG_0LA0LB_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666300). vm_cast_no_check (eq_refl (Some true)). Qed.
