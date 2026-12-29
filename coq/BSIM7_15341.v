(* BSIM7_15341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23993809333103 ops=25607257 p=12 *)
Lemma bsim_15341_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE0LB_1RA1LF_0RC0LG_1LD1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25607273). vm_cast_no_check (eq_refl (Some true)). Qed.
