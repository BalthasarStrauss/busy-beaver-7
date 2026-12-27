(* BSIM7_5993.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5993) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56029447035 ops=32413185 p=12 *)
Lemma bsim_5993_00 : halts (TM_from_str "1RB0RC_0RC0RC_1LD1RC_1LE1LF_1RA0LA_1LG0LE_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32413201). vm_cast_no_check (eq_refl (Some true)). Qed.
