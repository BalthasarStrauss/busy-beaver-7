(* BSIM7_9607.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9607) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140601679207009 ops=23879334 p=12 *)
Lemma bsim_9607_00 : halts (TM_from_str "1RB0LC_1LC0RA_0RB0LD_1LE0LA_1RB1LF_0LA0LG_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23879350). vm_cast_no_check (eq_refl (Some true)). Qed.
