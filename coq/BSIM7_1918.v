(* BSIM7_1918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56203037751 ops=27734034 p=9 *)
Lemma bsim_1918_00 : halts (TM_from_str "1RB1RG_1RC0RD_0RD0LE_1RE0RA_1LF0RC_1LC0LE_1RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 27734050). vm_cast_no_check (eq_refl (Some true)). Qed.
