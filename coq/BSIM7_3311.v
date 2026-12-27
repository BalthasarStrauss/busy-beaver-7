(* BSIM7_3311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=138547296413742 ops=38011348 p=12 *)
Lemma bsim_3311_00 : halts (TM_from_str "1RB1LE_1RC1LB_1LD0RB_---1LE_1LD0LF_1LB0LG_0LA1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38011364). vm_cast_no_check (eq_refl (Some true)). Qed.
