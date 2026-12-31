(* BSIM7_17894.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17894) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70205477813924 ops=20383127 p=7 *)
Lemma bsim_17894_00 : halts (TM_from_str "1RB0LD_1RC1RE_1LA0RE_0LA0LC_1RF0RA_0LG---_0RB0RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 20383143). vm_cast_no_check (eq_refl (Some true)). Qed.
