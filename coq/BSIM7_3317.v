(* BSIM7_3317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61192877065 ops=35909451 p=12 *)
Lemma bsim_3317_00 : halts (TM_from_str "1RB1LB_1LC1RB_---1LD_0LE1LF_1LA0LA_1LE1RG_1RD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35909467). vm_cast_no_check (eq_refl (Some true)). Qed.
