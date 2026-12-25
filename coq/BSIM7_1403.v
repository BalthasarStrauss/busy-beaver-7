(* BSIM7_1403.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1403) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31239441490493 ops=20863665 p=12 *)
Lemma bsim_1403_00 : halts (TM_from_str "1RB1LC_1RC0RB_1LD0RB_1LG0LE_1LA1LF_0LD---_0LB0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20863681). vm_cast_no_check (eq_refl (Some true)). Qed.
