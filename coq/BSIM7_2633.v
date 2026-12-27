(* BSIM7_2633.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2633) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153984715670 ops=33436033 p=12 *)
Lemma bsim_2633_00 : halts (TM_from_str "1RB1RG_1LC1RA_---1LD_1LE1LD_1RE1LF_0LC1LA_1RA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33436049). vm_cast_no_check (eq_refl (Some true)). Qed.
