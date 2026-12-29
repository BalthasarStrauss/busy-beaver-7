(* BSIM7_13122.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13122) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63974806413 ops=21815921 p=12 *)
Lemma bsim_13122_00 : halts (TM_from_str "1RB0LF_1LC1RB_1LE1LD_1RE0LA_1RF1RA_0LG0RB_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815937). vm_cast_no_check (eq_refl (Some true)). Qed.
