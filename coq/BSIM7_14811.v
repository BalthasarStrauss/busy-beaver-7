(* BSIM7_14811.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14811) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32819424868020 ops=25970063 p=12 *)
Lemma bsim_14811_00 : halts (TM_from_str "1RB1LD_0RC1RE_1LD0RG_0LE0LD_0RG1RF_0LA---_1RB1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25970079). vm_cast_no_check (eq_refl (Some true)). Qed.
