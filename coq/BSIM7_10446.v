(* BSIM7_10446.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10446) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54336373296259 ops=44554552 p=12 *)
Lemma bsim_10446_00 : halts (TM_from_str "1RB1LD_0RC0RA_1LD1RF_0LE---_1LA0LF_0LB1LG_1LC0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44554568). vm_cast_no_check (eq_refl (Some true)). Qed.
