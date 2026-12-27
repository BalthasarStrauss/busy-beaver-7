(* BSIM7_6534.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6534) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5121939618377 ops=25992765 p=12 *)
Lemma bsim_6534_00 : halts (TM_from_str "1RB1RF_1LC0RA_1LE1LD_1LE0LG_0LF0LB_1RA0LB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25992781). vm_cast_no_check (eq_refl (Some true)). Qed.
