(* BSIM7_12504.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12504) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=292103798944079 ops=29540244 p=12 *)
Lemma bsim_12504_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RF0LD_1LB1LE_1RA1LE_0RA1RG_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29540260). vm_cast_no_check (eq_refl (Some true)). Qed.
