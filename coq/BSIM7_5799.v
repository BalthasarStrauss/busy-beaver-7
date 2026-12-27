(* BSIM7_5799.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5799) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24850161037302 ops=29635877 p=9 *)
Lemma bsim_5799_00 : halts (TM_from_str "1RB0RF_1LC0RA_1RF0LD_1LE---_1LB0LC_1LG1RF_0RB0LB") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 29635893). vm_cast_no_check (eq_refl (Some true)). Qed.
