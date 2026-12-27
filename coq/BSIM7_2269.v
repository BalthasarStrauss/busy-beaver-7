(* BSIM7_2269.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2269) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34358689404232 ops=31747786 p=12 *)
Lemma bsim_2269_00 : halts (TM_from_str "1RB0RE_0RC1RG_1LD1RB_1RA0LF_1RC0RA_1LD0LF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31747802). vm_cast_no_check (eq_refl (Some true)). Qed.
