(* BSIM7_2116.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2116) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93803510745 ops=30003419 p=8 *)
Lemma bsim_2116_00 : halts (TM_from_str "1RB1RD_0LC0RA_1LE1RD_1RC0LE_0LG1LF_1LA0LB_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30003435). vm_cast_no_check (eq_refl (Some true)). Qed.
