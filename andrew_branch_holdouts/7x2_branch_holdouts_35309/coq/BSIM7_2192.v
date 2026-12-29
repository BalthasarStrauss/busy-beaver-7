(* BSIM7_2192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10861051192 ops=10323705 p=6 *)
Lemma bsim_2192_00 : halts (TM_from_str "1RB0LC_1LC0RE_1RB1LD_1LA1LG_0LF0RB_1LD---_0LA1RF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 10323721). vm_cast_no_check (eq_refl (Some true)). Qed.
