(* BSIM7_4199.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4199) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15077140131266 ops=25700096 p=4 *)
Lemma bsim_4199_00 : halts (TM_from_str "1RB0LA_1LC0RF_1RD0LC_0LE---_0RG1LA_1RE1RF_1RC1RB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25700112). vm_cast_no_check (eq_refl (Some true)). Qed.
