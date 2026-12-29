(* BSIM7_12409.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12409) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=199862062736 ops=40222318 p=12 *)
Lemma bsim_12409_00 : halts (TM_from_str "1RB1LF_1RC1RA_0LD1RE_0LA1LD_1RG0RD_1RE1LC_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40222334). vm_cast_no_check (eq_refl (Some true)). Qed.
