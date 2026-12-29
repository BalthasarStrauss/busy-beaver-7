(* BSIM7_1289.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1289) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=620944580881421 ops=93806078 p=12 *)
Lemma bsim_1289_00 : halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LC_0RC0RF_0RE1RG_0RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 93806094). vm_cast_no_check (eq_refl (Some true)). Qed.
