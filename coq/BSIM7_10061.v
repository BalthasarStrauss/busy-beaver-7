(* BSIM7_10061.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10061) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24840400369903 ops=20911180 p=12 *)
Lemma bsim_10061_00 : halts (TM_from_str "1RB0RA_1LC0LD_0LF1LD_1LE0RF_1LB0LC_1RA0LG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20911196). vm_cast_no_check (eq_refl (Some true)). Qed.
