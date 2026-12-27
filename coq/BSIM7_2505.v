(* BSIM7_2505.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2505) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=193907383468828 ops=34423369 p=12 *)
Lemma bsim_2505_00 : halts (TM_from_str "1RB0LC_1LC0RE_1LD0RC_0LE1LG_1LF1LA_1RC0RG_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34423385). vm_cast_no_check (eq_refl (Some true)). Qed.
