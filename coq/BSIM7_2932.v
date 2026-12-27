(* BSIM7_2932.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2932) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155406247455071 ops=22001594 p=10 *)
Lemma bsim_2932_00 : halts (TM_from_str "1RB---_1LC1LD_0LG1LA_1RF1RE_0LA0LB_0RB0RF_1LE0RB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22001610). vm_cast_no_check (eq_refl (Some true)). Qed.
