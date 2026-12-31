(* BSIM7_17832.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17832) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31534574483941 ops=24776316 p=12 *)
Lemma bsim_17832_00 : halts (TM_from_str "1RB1LD_0RC0RB_1LD1LA_0LE0LF_1LA0RC_1LG---_0LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24776332). vm_cast_no_check (eq_refl (Some true)). Qed.
