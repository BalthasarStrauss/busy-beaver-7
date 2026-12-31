(* BSIM7_17619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2332560069875 ops=20353323 p=9 *)
Lemma bsim_17619_00 : halts (TM_from_str "1RB0LE_0LC1RD_1LA0LB_1LA0RD_1LF1LC_1LD0LG_---1LE") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 20353339). vm_cast_no_check (eq_refl (Some true)). Qed.
