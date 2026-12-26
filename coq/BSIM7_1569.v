(* BSIM7_1569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41362010067 ops=24513171 p=9 *)
Lemma bsim_1569_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LA0RA_0RE1LE_0LF0LA_0RC0LG_---0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 24513187). vm_cast_no_check (eq_refl (Some true)). Qed.
