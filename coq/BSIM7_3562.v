(* BSIM7_3562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31923267110170 ops=33436033 p=12 *)
Lemma bsim_3562_00 : halts (TM_from_str "1RB1RG_1LC0LA_---1LD_1LE0RB_1RE1LF_0LC1LA_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33436049). vm_cast_no_check (eq_refl (Some true)). Qed.
