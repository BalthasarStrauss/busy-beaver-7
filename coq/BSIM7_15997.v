(* BSIM7_15997.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15997) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39411005731 ops=23996355 p=12 *)
Lemma bsim_15997_00 : halts (TM_from_str "1RB1LF_1LC0RA_1RD1LB_---0RE_0RF1RB_0LG1LF_1RC1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23996371). vm_cast_no_check (eq_refl (Some true)). Qed.
