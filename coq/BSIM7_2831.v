(* BSIM7_2831.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2831) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138938837784355 ops=35488218 p=12 *)
Lemma bsim_2831_00 : halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_0LE---_1LA1RG_0RA1LG_1LE1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35488234). vm_cast_no_check (eq_refl (Some true)). Qed.
