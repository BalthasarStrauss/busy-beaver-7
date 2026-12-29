(* BSIM7_6236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14923658728 ops=106353850 p=11 *)
Lemma bsim_6236_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LE_1LC0LA_0LF0RD_0LG---_1LC1LA") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 106353866). vm_cast_no_check (eq_refl (Some true)). Qed.
