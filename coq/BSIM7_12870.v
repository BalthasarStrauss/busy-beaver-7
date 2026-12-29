(* BSIM7_12870.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12870) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24040802221490 ops=32200260 p=12 *)
Lemma bsim_12870_00 : halts (TM_from_str "1RB1LF_1LC1RE_1LD1LC_1LE0RE_1LA0RB_0LG---_1LC1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32200276). vm_cast_no_check (eq_refl (Some true)). Qed.
