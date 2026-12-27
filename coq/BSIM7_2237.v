(* BSIM7_2237.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2237) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106894806213717 ops=31431120 p=10 *)
Lemma bsim_2237_00 : halts (TM_from_str "1RB0LA_1RC1RG_0RD0LA_1LE0RF_1LA1RF_1RB1RC_---1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 31431136). vm_cast_no_check (eq_refl (Some true)). Qed.
