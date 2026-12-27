(* BSIM7_8218.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8218) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89173614940834 ops=38410342 p=12 *)
Lemma bsim_8218_00 : halts (TM_from_str "1RB0LF_1LC0RD_1LA0LB_1RB1LE_0RB---_0LG1LD_1RB0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38410358). vm_cast_no_check (eq_refl (Some true)). Qed.
