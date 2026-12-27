(* BSIM7_10577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2485038775882 ops=25312247 p=4 *)
Lemma bsim_10577_00 : halts (TM_from_str "1RB0RC_0LA0RA_1RD---_1LE1RB_1LF0LE_0LG0LD_1RC0LD") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 25312263). vm_cast_no_check (eq_refl (Some true)). Qed.
