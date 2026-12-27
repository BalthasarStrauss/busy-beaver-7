(* BSIM7_5947.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5947) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=99311060459885 ops=25118882 p=12 *)
Lemma bsim_5947_00 : halts (TM_from_str "1RB1RE_0RC---_1LD0RF_0LA0LD_1RC0RG_1RE0RA_1LC1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25118898). vm_cast_no_check (eq_refl (Some true)). Qed.
