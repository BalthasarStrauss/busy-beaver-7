(* BSIM7_9716.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9716) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=114255580264 ops=40143708 p=12 *)
Lemma bsim_9716_00 : halts (TM_from_str "1RB1LD_1RC0LG_1LA1RE_0LA0LB_1RC1RF_---1RA_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40143724). vm_cast_no_check (eq_refl (Some true)). Qed.
