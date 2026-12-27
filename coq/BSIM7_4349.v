(* BSIM7_4349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130132839441869 ops=31431120 p=10 *)
Lemma bsim_4349_00 : halts (TM_from_str "1RB0LA_1LC1RG_1LE1RD_1RB1RE_0RF0LA_1LC0RD_---1RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.
