(* BSIM7_1379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46443269829 ops=23122961 p=12 *)
Lemma bsim_1379_00 : halts (TM_from_str "1RB1LE_0RC1RB_1LD0RF_1LA1LC_0LD1LG_1RC0LA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23122977). vm_cast_no_check (eq_refl (Some true)). Qed.
