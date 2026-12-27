(* BSIM7_8703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=180945033178152 ops=40428165 p=12 *)
Lemma bsim_8703_00 : halts (TM_from_str "1RB0LE_0RC1RE_1RD0LA_1LA1RA_1RF0RC_0LG---_0LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40428181). vm_cast_no_check (eq_refl (Some true)). Qed.
