(* BSIM7_9482.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9482) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=156163497228241 ops=42570279 p=12 *)
Lemma bsim_9482_00 : halts (TM_from_str "1RB0RA_1LC0RA_0LD1LC_1LE1RG_1LF1LB_1RB1LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42570295). vm_cast_no_check (eq_refl (Some true)). Qed.
