(* BSIM7_15901.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15901) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=9855372266269 ops=27640818 p=6 *)
Lemma bsim_15901_00 : halts (TM_from_str "1RB1LD_1RC1RB_0LD0RB_1LA1RE_1LF1LG_---0LC_0LD1LE") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 27640834). vm_cast_no_check (eq_refl (Some true)). Qed.
