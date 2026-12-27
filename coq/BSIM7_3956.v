(* BSIM7_3956.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3956) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=155420968489 ops=26827594 p=12 *)
Lemma bsim_3956_00 : halts (TM_from_str "1RB1RE_1RC0RG_1LD0LE_1LA0RA_1LF1RA_---1LG_0LA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26827610). vm_cast_no_check (eq_refl (Some true)). Qed.
