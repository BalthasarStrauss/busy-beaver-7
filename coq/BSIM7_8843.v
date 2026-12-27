(* BSIM7_8843.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8843) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105153485482200 ops=40774298 p=10 *)
Lemma bsim_8843_00 : halts (TM_from_str "1RB1LF_1RC0RB_1LD0RB_0LE1LD_1LA0RG_0LG---_1RG1LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 40774314). vm_cast_no_check (eq_refl (Some true)). Qed.
