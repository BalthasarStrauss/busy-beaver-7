(* BSIM7_16571.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16571) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=105553359538928 ops=21945613 p=10 *)
Lemma bsim_16571_00 : halts (TM_from_str "1RB1LD_1LC1RA_1RD0LC_1LE0RB_1LG1LF_1LD---_0LB0LG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 21945629). vm_cast_no_check (eq_refl (Some true)). Qed.
