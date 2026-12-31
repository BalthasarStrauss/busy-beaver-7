(* BSIM7_17026.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17026) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=77683995246 ops=23544402 p=12 *)
Lemma bsim_17026_00 : halts (TM_from_str "1RB0RD_0RC1RB_0RD1RC_1LE0RD_0LF1LG_1LA0LD_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23544418). vm_cast_no_check (eq_refl (Some true)). Qed.
