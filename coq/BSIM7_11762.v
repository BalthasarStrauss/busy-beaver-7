(* BSIM7_11762.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11762) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39668567472801 ops=29684431 p=10 *)
Lemma bsim_11762_00 : halts (TM_from_str "1RB1RA_1LC0RA_---0RD_0LF1LE_1LD1LG_1LG1LD_1RB0LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 29684447). vm_cast_no_check (eq_refl (Some true)). Qed.
