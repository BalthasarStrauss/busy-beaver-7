(* BSIM7_11209.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11209) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32301203514935 ops=46555160 p=8 *)
Lemma bsim_11209_00 : halts (TM_from_str "1RB0LD_1RC1LC_1LD0RE_1RC0LA_0RF1RB_1LG1RG_0RB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46555176). vm_cast_no_check (eq_refl (Some true)). Qed.
