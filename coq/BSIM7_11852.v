(* BSIM7_11852.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11852) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6122622714597 ops=30154166 p=7 *)
Lemma bsim_11852_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD0LG_1LE0LF_1RF0LC_1RA1LD_---0RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 30154182). vm_cast_no_check (eq_refl (Some true)). Qed.
