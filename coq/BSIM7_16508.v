(* BSIM7_16508.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16508) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40144079546669 ops=22088117 p=12 *)
Lemma bsim_16508_00 : halts (TM_from_str "1RB0RA_0LC1LD_1LE0RD_1LB1LG_1LF0LB_1RA1LB_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22088133). vm_cast_no_check (eq_refl (Some true)). Qed.
