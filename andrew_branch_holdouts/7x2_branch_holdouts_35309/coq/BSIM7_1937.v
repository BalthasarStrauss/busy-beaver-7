(* BSIM7_1937.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1937) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4012547523681 ops=7706557 p=12 *)
Lemma bsim_1937_00 : halts (TM_from_str "1RB0LD_1RC1LG_1RD0RC_1LE0LF_0LB1LE_---0RB_1RE0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7706573). vm_cast_no_check (eq_refl (Some true)). Qed.
