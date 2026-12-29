(* BSIM7_13090.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13090) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63159906674599 ops=36337430 p=12 *)
Lemma bsim_13090_00 : halts (TM_from_str "1RB---_0LC1LB_0LD1LA_1LE0RB_1RF1RG_0RF0RE_1LB1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36337446). vm_cast_no_check (eq_refl (Some true)). Qed.
