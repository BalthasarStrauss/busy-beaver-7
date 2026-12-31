(* BSIM7_18173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56274048064 ops=21717525 p=12 *)
Lemma bsim_18173_00 : halts (TM_from_str "1RB0LB_1RC1RG_0RD0LA_1RE1RD_1LF0LC_---1LG_1LA1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21717541). vm_cast_no_check (eq_refl (Some true)). Qed.
