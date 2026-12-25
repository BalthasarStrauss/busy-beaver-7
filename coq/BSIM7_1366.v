(* BSIM7_1366.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1366) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84856109126 ops=22957382 p=12 *)
Lemma bsim_1366_00 : halts (TM_from_str "1RB1RG_1LC1LD_---0RB_1LE1RD_1LF1LG_1RE0LB_0LD0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22957398). vm_cast_no_check (eq_refl (Some true)). Qed.
