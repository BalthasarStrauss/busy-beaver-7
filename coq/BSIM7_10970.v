(* BSIM7_10970.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10970) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135429424486618 ops=46401232 p=12 *)
Lemma bsim_10970_00 : halts (TM_from_str "1RB0RF_0RC1LF_1RD1LG_0RE1RC_1LF0LA_0LB0LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46401248). vm_cast_no_check (eq_refl (Some true)). Qed.
