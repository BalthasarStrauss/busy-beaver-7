(* BSIM7_2762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30214903672 ops=22824892 p=12 *)
Lemma bsim_2762_00 : halts (TM_from_str "1RB---_0LC1RD_1RD1LB_0RE0RC_1RF1LA_1LG1LC_0RA1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22824908). vm_cast_no_check (eq_refl (Some true)). Qed.
