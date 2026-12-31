(* BSIM7_15751.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15751) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=142058758119356 ops=27401053 p=12 *)
Lemma bsim_15751_00 : halts (TM_from_str "1RB0LC_1LA1RC_0RD0LE_1LB0RA_0LG1LF_1LF1RD_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27401069). vm_cast_no_check (eq_refl (Some true)). Qed.
