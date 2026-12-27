(* BSIM7_5983.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5983) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137827455231568 ops=30406579 p=12 *)
Lemma bsim_5983_00 : halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_0LE0LD_0RA1LF_0LC1RC_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30406595). vm_cast_no_check (eq_refl (Some true)). Qed.
