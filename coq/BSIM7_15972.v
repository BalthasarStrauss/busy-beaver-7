(* BSIM7_15972.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15972) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92792275004 ops=21656168 p=10 *)
Lemma bsim_15972_00 : halts (TM_from_str "1RB0LD_0RC0RG_1RD0LF_1RE1RA_0LC0RB_1LD1LA_1LE---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21656184). vm_cast_no_check (eq_refl (Some true)). Qed.
