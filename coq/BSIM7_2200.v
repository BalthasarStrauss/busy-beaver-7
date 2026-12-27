(* BSIM7_2200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3334196099974 ops=30998314 p=6 *)
Lemma bsim_2200_00 : halts (TM_from_str "1RB1LG_1LC1LD_1LE0RD_0LF0RE_1RF0LB_1RC0LG_---0LA") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 30998330). vm_cast_no_check (eq_refl (Some true)). Qed.
