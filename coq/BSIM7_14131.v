(* BSIM7_14131.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14131) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=100930543445 ops=20327137 p=12 *)
Lemma bsim_14131_00 : halts (TM_from_str "1RB0RF_1LC0RE_0LE0RD_1LB1LD_0RA0LF_1RE0LG_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20327153). vm_cast_no_check (eq_refl (Some true)). Qed.
