(* BSIM7_4118.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4118) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19264441494 ops=33617269 p=4 *)
Lemma bsim_4118_00 : halts (TM_from_str "1RB0LG_1RC0RE_0LD0LF_0RA1LE_1RC1LC_0LA1RA_---1LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 33617285). vm_cast_no_check (eq_refl (Some true)). Qed.
