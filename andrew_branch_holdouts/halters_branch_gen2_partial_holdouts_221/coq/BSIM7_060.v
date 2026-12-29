(* BSIM7_060.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 60) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55586228066989 ops=28661183 p=12 *)
Lemma bsim_060_00 : halts (TM_from_str "1RB0LE_1LC1RD_1LD0LC_0RA0RE_1RF0LA_0RA1RG_---1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28661199). vm_cast_no_check (eq_refl (Some true)). Qed.
