(* BSIM7_9101.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9101) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79364609696 ops=24600927 p=12 *)
Lemma bsim_9101_00 : halts (TM_from_str "1RB0RA_1LC0LD_1RD1LD_0LB0RE_1RA1LF_0LE1LG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24600943). vm_cast_no_check (eq_refl (Some true)). Qed.
