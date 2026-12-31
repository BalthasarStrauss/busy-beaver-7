(* BSIM7_18207.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18207) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53525396051417 ops=22088117 p=12 *)
Lemma bsim_18207_00 : halts (TM_from_str "1RB0RA_0LC1LD_1LE0RD_1LB0LG_1LF0LB_1RA0RB_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22088133). vm_cast_no_check (eq_refl (Some true)). Qed.
