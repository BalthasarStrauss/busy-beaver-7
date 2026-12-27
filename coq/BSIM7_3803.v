(* BSIM7_3803.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3803) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80361619866726 ops=23920449 p=12 *)
Lemma bsim_3803_00 : halts (TM_from_str "1RB1LD_1RC0RB_1LA1LD_0LE1LA_1LB0LF_1LE1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23920465). vm_cast_no_check (eq_refl (Some true)). Qed.
