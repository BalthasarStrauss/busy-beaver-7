(* BSIM7_12167.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12167) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=103574339508608 ops=31509899 p=7 *)
Lemma bsim_12167_00 : halts (TM_from_str "1RB0LD_1LC1RE_0RD0RC_0LE1LG_0RF1LC_0LG0LG_1LA---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
