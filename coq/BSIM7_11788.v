(* BSIM7_11788.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11788) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7068902549178 ops=23622468 p=12 *)
Lemma bsim_11788_00 : halts (TM_from_str "1RB1LA_0LC0LE_0LA1RD_1RC0RD_1LG1LF_0LA0LE_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23622484). vm_cast_no_check (eq_refl (Some true)). Qed.
