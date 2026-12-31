(* BSIM7_16666.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16666) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=623361557198 ops=22756855 p=10 *)
Lemma bsim_16666_00 : halts (TM_from_str "1RB0LC_0RC0RB_1LD1LG_0LE0RE_1LF0LD_1LA1RE_0RD---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22756871). vm_cast_no_check (eq_refl (Some true)). Qed.
