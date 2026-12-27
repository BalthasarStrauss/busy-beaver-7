(* BSIM7_7983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=175921977891338 ops=20534692 p=12 *)
Lemma bsim_7983_00 : halts (TM_from_str "1RB1LC_1LC1RG_0RF1LD_0LE0LF_0RB1RA_---1LA_1RD0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20534708). vm_cast_no_check (eq_refl (Some true)). Qed.
