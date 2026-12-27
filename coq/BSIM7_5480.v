(* BSIM7_5480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63826260768933 ops=34789061 p=12 *)
Lemma bsim_5480_00 : halts (TM_from_str "1RB1LE_0LC0RB_0RA1LD_1LC1LF_1RD0LB_---0LG_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34789077). vm_cast_no_check (eq_refl (Some true)). Qed.
