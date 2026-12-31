(* BSIM7_16341.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16341) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26357560422763 ops=21461141 p=12 *)
Lemma bsim_16341_00 : halts (TM_from_str "1RB0LC_1LC0RB_0LF1LD_0LE1LG_1RA0LA_0RA1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21461157). vm_cast_no_check (eq_refl (Some true)). Qed.
