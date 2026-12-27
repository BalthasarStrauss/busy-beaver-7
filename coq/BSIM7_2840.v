(* BSIM7_2840.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2840) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80792511497577 ops=35666284 p=12 *)
Lemma bsim_2840_00 : halts (TM_from_str "1RB1RA_1RC0RB_0LD0LA_0LE1LD_1LF1LG_0LA0LB_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35666300). vm_cast_no_check (eq_refl (Some true)). Qed.
