(* BSIM7_4329.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4329) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55864638813 ops=28326246 p=12 *)
Lemma bsim_4329_00 : halts (TM_from_str "1RB1LE_0RC1LE_1LD0RA_0RE1LF_0LA1RC_1LD0LG_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28326262). vm_cast_no_check (eq_refl (Some true)). Qed.
