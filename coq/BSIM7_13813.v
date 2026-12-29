(* BSIM7_13813.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13813) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14617404439936 ops=22223113 p=12 *)
Lemma bsim_13813_00 : halts (TM_from_str "1RB0RE_0RC1RE_1LD0RF_1LA1RB_1LG0LC_0RD---_1LE0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22223129). vm_cast_no_check (eq_refl (Some true)). Qed.
