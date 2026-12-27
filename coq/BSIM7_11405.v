(* BSIM7_11405.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11405) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=360530703025292 ops=47237178 p=12 *)
Lemma bsim_11405_00 : halts (TM_from_str "1RB0LD_1RC1RG_1RD0LG_1RE1LF_0LD---_0LA1LF_1RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47237194). vm_cast_no_check (eq_refl (Some true)). Qed.
