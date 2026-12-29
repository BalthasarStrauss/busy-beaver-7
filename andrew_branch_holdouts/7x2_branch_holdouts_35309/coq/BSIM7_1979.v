(* BSIM7_1979.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3164321202963 ops=7956270 p=12 *)
Lemma bsim_1979_00 : halts (TM_from_str "1RB0LG_0LC1LB_1RD1LA_0RE0RD_1LF1RD_0RB---_0LA0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7956286). vm_cast_no_check (eq_refl (Some true)). Qed.
