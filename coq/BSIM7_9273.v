(* BSIM7_9273.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9273) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=131000385893556 ops=41597351 p=12 *)
Lemma bsim_9273_00 : halts (TM_from_str "1RB0LG_1RC1RB_1RD0RA_1LE1RB_1LA0LF_---1LC_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41597367). vm_cast_no_check (eq_refl (Some true)). Qed.
