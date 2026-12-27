(* BSIM7_8795.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8795) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57608175078 ops=40533853 p=8 *)
Lemma bsim_8795_00 : halts (TM_from_str "1RB1RF_1LC1RA_0RA0LD_1LE1LG_1LF0LC_0RA0RC_---0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40533869). vm_cast_no_check (eq_refl (Some true)). Qed.
