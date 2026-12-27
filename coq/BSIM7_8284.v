(* BSIM7_8284.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8284) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=169162431216 ops=38961978 p=8 *)
Lemma bsim_8284_00 : halts (TM_from_str "1RB1RC_0LA1RB_1LD1RA_---0LE_1LF0LG_1RF0RA_0LD0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38961994). vm_cast_no_check (eq_refl (Some true)). Qed.
