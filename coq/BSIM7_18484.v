(* BSIM7_18484.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18484) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6872319910800 ops=20969729 p=12 *)
Lemma bsim_18484_00 : halts (TM_from_str "1RB0LC_0RC0RD_1LD0RG_0LE0LA_1LF0LD_0RC1RA_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20969745). vm_cast_no_check (eq_refl (Some true)). Qed.
