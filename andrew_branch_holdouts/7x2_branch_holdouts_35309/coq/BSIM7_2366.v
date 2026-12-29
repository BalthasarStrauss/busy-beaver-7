(* BSIM7_2366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44269036013 ops=14499738 p=10 *)
Lemma bsim_2366_00 : halts (TM_from_str "1RB1RF_1RC0RA_1LD0RE_0RB0LE_0LF0LC_0RG0LD_1RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 14499754). vm_cast_no_check (eq_refl (Some true)). Qed.
