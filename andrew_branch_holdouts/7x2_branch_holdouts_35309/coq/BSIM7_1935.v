(* BSIM7_1935.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1935) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3210046033125 ops=7706557 p=12 *)
Lemma bsim_1935_00 : halts (TM_from_str "1RB0LD_1RC1LF_1RD0RC_1LE0LG_0LB0RB_1LE0LA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7706573). vm_cast_no_check (eq_refl (Some true)). Qed.
