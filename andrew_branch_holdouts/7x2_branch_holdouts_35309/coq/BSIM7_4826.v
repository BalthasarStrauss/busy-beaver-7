(* BSIM7_4826.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4826) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92604468207 ops=38845792 p=12 *)
Lemma bsim_4826_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LB_0RA1RF_0LG1LF_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38845808). vm_cast_no_check (eq_refl (Some true)). Qed.
