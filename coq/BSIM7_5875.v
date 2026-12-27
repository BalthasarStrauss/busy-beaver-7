(* BSIM7_5875.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5875) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19779905214923 ops=36748239 p=8 *)
Lemma bsim_5875_00 : halts (TM_from_str "1RB1LA_1LB1LC_1RD0LG_0RC1RE_---1RF_1RA0RF_0LC1LD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 36748255). vm_cast_no_check (eq_refl (Some true)). Qed.
