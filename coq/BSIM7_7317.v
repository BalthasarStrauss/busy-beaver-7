(* BSIM7_7317.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7317) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70322141451 ops=20003829 p=12 *)
Lemma bsim_7317_00 : halts (TM_from_str "1RB0RF_0RC0RA_1LC1LD_0LE1LE_1LA0LF_0RB0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20003845). vm_cast_no_check (eq_refl (Some true)). Qed.
