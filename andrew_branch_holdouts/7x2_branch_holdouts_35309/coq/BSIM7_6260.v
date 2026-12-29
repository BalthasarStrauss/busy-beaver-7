(* BSIM7_6260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14923693964 ops=106354180 p=11 *)
Lemma bsim_6260_00 : halts (TM_from_str "1RB1RF_1RC0RB_1LD0LF_1RB1LE_1LC0LD_0LG0RG_0LA---") c0.
Proof. apply (accel_halts _ 11 (N.to_nat 200000) 106354196). vm_cast_no_check (eq_refl (Some true)). Qed.
