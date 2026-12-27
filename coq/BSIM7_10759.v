(* BSIM7_10759.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10759) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67306709923668 ops=45107950 p=12 *)
Lemma bsim_10759_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LG1LE_1LF0LC_1LA1RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45107966). vm_cast_no_check (eq_refl (Some true)). Qed.
