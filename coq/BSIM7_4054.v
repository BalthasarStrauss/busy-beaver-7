(* BSIM7_4054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23651758170235 ops=25122545 p=12 *)
Lemma bsim_4054_00 : halts (TM_from_str "1RB1LF_1RC1RG_1RD1RA_0RE0LE_1LF1RC_0LA0LF_0RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25122561). vm_cast_no_check (eq_refl (Some true)). Qed.
