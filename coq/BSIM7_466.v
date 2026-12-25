(* BSIM7_466.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 466) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=172448820955 ops=66558212 p=12 *)
Lemma bsim_466_00 : halts (TM_from_str "1RB0LB_1LA0LC_1LB0RD_1RE0RE_1RB1RF_0LF1LG_---1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 66558228). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=58862211170 ops=88632367 p=4 *)
Lemma bsim_466_01 : halts (TM_from_str "1RB0RE_1LC0LD_1RA0RD_---1LB_1RG1LF_0LE1LA_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 88632383). vm_cast_no_check (eq_refl (Some true)). Qed.
