(* BSIM7_5219.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5219) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75543353587636 ops=23208097 p=12 *)
Lemma bsim_5219_00 : halts (TM_from_str "1RB0RE_1LC0RE_0LF1LD_0LE---_1RF1RG_0RA0LB_1LG1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23208113). vm_cast_no_check (eq_refl (Some true)). Qed.
