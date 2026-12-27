(* BSIM7_10566.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10566) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45583761666 ops=23947749 p=12 *)
Lemma bsim_10566_00 : halts (TM_from_str "1RB1LA_1RC0RG_1RD0RD_1RE1LB_1LF0LA_---1LG_0LE1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23947765). vm_cast_no_check (eq_refl (Some true)). Qed.
