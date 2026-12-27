(* BSIM7_8881.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8881) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16175536205620 ops=40915048 p=6 *)
Lemma bsim_8881_00 : halts (TM_from_str "1RB---_0RC0RF_1RD0LE_1LC0RB_1LF0LA_0RG0LD_1RB0LD") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 40915064). vm_cast_no_check (eq_refl (Some true)). Qed.
