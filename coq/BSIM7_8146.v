(* BSIM7_8146.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8146) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 TC steps=88810339671 ops=36629130 p=8 *)
Lemma bsim_8146_00 : ~ halts (TM_from_str "1RB1RF_1LC1RA_0LD0LD_1LE1LA_0RD1LF_0RB0LG_---1LD") c0.
Proof. apply (accel_nonhalts _ 8 (N.to_nat 200000) 36629146). vm_cast_no_check (eq_refl (Some false)). Qed.
