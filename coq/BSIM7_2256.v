(* BSIM7_2256.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2256) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672569516775 ops=31518093 p=7 *)
Lemma bsim_2256_00 : halts (TM_from_str "1RB0LG_0LC1RD_1LA0RC_0RE1LC_0LF0LC_1LA---_0LD1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31518109). vm_cast_no_check (eq_refl (Some true)). Qed.
