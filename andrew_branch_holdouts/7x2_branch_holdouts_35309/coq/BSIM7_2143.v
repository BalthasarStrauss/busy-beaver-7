(* BSIM7_2143.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2143) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5883930625625 ops=9324459 p=12 *)
Lemma bsim_2143_00 : halts (TM_from_str "1RB0LE_1LC0RB_0RD0LD_1LA1RB_1RB0LF_1LG---_0LB1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 9324475). vm_cast_no_check (eq_refl (Some true)). Qed.
