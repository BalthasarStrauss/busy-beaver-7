(* BSIM7_13274.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13274) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131096322100548 ops=41009789 p=10 *)
Lemma bsim_13274_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LE0LD_0LB0RE_1RA0LA_0RG1LB_0RB---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 41009805). vm_cast_no_check (eq_refl (Some true)). Qed.
