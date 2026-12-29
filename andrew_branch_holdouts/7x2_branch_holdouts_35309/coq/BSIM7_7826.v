(* BSIM7_7826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3543439466442 ops=484869300 p=6 *)
Lemma bsim_7826_00 : halts (TM_from_str "1RB---_0LC0LA_1LE0LD_1LC0LG_1RF1LC_0LG0RF_0RE1LB") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 484869316). vm_cast_no_check (eq_refl (Some true)). Qed.
