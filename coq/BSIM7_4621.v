(* BSIM7_4621.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4621) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=88719132197258 ops=34759217 p=12 *)
Lemma bsim_4621_00 : halts (TM_from_str "1RB0LA_1RC1RF_1RD0RG_1LE0RE_0RF1LA_0RB0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34759233). vm_cast_no_check (eq_refl (Some true)). Qed.
