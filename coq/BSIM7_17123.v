(* BSIM7_17123.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17123) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22162966036860 ops=20683367 p=12 *)
Lemma bsim_17123_00 : halts (TM_from_str "1RB0LE_1RC0RE_1RD0RG_1LA0RC_1RA0LF_1LA1LE_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20683383). vm_cast_no_check (eq_refl (Some true)). Qed.
