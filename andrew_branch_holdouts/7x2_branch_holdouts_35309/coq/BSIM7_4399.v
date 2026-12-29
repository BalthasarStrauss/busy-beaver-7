(* BSIM7_4399.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4399) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15805787244 ops=50237486 p=4 *)
Lemma bsim_4399_00 : halts (TM_from_str "1RB0LF_0RC0RF_1LD1RB_0LE0LD_0LF0LC_1RG---_0RA0LB") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 50237502). vm_cast_no_check (eq_refl (Some true)). Qed.
