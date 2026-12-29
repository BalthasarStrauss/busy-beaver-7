(* BSIM7_1941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407535547052 ops=7706557 p=12 *)
Lemma bsim_1941_00 : halts (TM_from_str "1RB0LG_1RC1LE_0RD0RC_1LE1RC_1LF0LA_0LB0RB_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7706573). vm_cast_no_check (eq_refl (Some true)). Qed.
