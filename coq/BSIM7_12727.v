(* BSIM7_12727.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12727) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111541603600937 ops=34103007 p=7 *)
Lemma bsim_12727_00 : halts (TM_from_str "1RB1RD_0RC0RB_0LD1LF_0RE1LB_0LF0LB_1LG---_1RA0LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34103023). vm_cast_no_check (eq_refl (Some true)). Qed.
