(* BSIM7_12168.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12168) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79672578464934 ops=31509899 p=7 *)
Lemma bsim_12168_00 : halts (TM_from_str "1RB0LG_1LC1RD_1LA0RC_0RE1LC_1LD0LF_1LA---_0LD1LF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 31509915). vm_cast_no_check (eq_refl (Some true)). Qed.
