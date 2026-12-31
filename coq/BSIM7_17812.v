(* BSIM7_17812.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17812) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14773506118794 ops=22761096 p=4 *)
Lemma bsim_17812_00 : halts (TM_from_str "1RB1RC_1LC1RG_0RF1LD_1LE0LB_0RE0RD_1RA1LF_0RD---") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 22761112). vm_cast_no_check (eq_refl (Some true)). Qed.
