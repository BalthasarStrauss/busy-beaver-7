(* BSIM7_18309.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18309) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4716869191110 ops=22621454 p=8 *)
Lemma bsim_18309_00 : halts (TM_from_str "1RB1LE_0RC0LA_1RD1RC_1LA0LF_0LA1LD_1LG0RA_---0LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 22621470). vm_cast_no_check (eq_refl (Some true)). Qed.
