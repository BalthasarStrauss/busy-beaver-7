(* BSIM7_6239.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6239) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14923658981 ops=106353852 p=11 *)
Lemma bsim_6239_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_0LG---_1LC0LE") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 106353868). vm_cast_no_check (eq_refl (Some true)). Qed.
