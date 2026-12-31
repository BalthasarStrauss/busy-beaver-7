(* BSIM7_17085.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17085) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=447110509006 ops=23274599 p=12 *)
Lemma bsim_17085_00 : halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF---_1RC0RD_0LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23274615). vm_cast_no_check (eq_refl (Some true)). Qed.
