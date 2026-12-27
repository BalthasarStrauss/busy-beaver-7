(* BSIM7_6203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32091726608268 ops=37611326 p=12 *)
Lemma bsim_6203_00 : halts (TM_from_str "1RB1LA_0LC1LG_1RE1RD_1RC0RD_0RF0LA_0LF0LA_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37611342). vm_cast_no_check (eq_refl (Some true)). Qed.
