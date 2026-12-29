(* BSIM7_13024.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13024) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62788609607497 ops=28362161 p=12 *)
Lemma bsim_13024_00 : halts (TM_from_str "1RB0LD_0RC0RB_1RD1RB_0LE1LF_1LA1LD_1LE1LG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28362177). vm_cast_no_check (eq_refl (Some true)). Qed.
