(* BSIM7_11675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84749403456 ops=20107489 p=8 *)
Lemma bsim_11675_00 : halts (TM_from_str "1RB0LD_1LC0RB_0LE1LD_1LA1RD_0RA1LF_1LD0LG_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20107505). vm_cast_no_check (eq_refl (Some true)). Qed.
