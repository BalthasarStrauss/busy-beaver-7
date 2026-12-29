(* BSIM7_11752.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11752) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=173054806102840 ops=27744914 p=10 *)
Lemma bsim_11752_00 : halts (TM_from_str "1RB1RF_1LC0RB_0LA1RD_1LG1RE_1LF1RB_---0LD_1LA0RC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 27744930). vm_cast_no_check (eq_refl (Some true)). Qed.
