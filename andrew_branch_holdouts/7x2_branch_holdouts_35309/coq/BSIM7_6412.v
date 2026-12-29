(* BSIM7_6412.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6412) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=582101593877379 ops=120788624 p=8 *)
Lemma bsim_6412_00 : halts (TM_from_str "1RB1RD_1RC1RG_0LD0RB_---0LE_1LB0LF_1LE1LG_1LD0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 120788640). vm_cast_no_check (eq_refl (Some true)). Qed.
