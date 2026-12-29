(* BSIM7_1939.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1939) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2407532275972 ops=7706557 p=12 *)
Lemma bsim_1939_00 : halts (TM_from_str "1RB0LE_1RC1LG_0RD0RC_1LE1RC_1LF---_0LB1LF_1LF0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7706573). vm_cast_no_check (eq_refl (Some true)). Qed.
