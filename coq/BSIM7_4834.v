(* BSIM7_4834.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4834) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36722369260026 ops=30145952 p=12 *)
Lemma bsim_4834_00 : halts (TM_from_str "1RB1LD_1RC1RG_0RD0RB_0LE0LD_1LF0RE_1LA0LC_---1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30145968). vm_cast_no_check (eq_refl (Some true)). Qed.
