(* BSIM7_10758.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10758) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67306759663152 ops=45107950 p=12 *)
Lemma bsim_10758_00 : halts (TM_from_str "1RB0LD_0LC0RB_1RA1LC_1LG1LE_1LF0LC_1LA0RC_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45107966). vm_cast_no_check (eq_refl (Some true)). Qed.
