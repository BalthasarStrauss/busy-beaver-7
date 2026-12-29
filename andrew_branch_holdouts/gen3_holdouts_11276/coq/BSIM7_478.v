(* BSIM7_478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13501193917 ops=11998675 p=12 *)
Lemma bsim_478_00 : halts (TM_from_str "1RB1LE_1LC1RD_1LA0LB_0RB0RC_1LF1LD_0RG1LC_---0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 11998691). vm_cast_no_check (eq_refl (Some true)). Qed.
