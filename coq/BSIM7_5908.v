(* BSIM7_5908.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5908) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=575333528823316 ops=37073094 p=12 *)
Lemma bsim_5908_00 : halts (TM_from_str "1RB0RC_0LC0RG_1LA0LD_1RA1LE_1RF0RF_1LC1LF_---1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37073110). vm_cast_no_check (eq_refl (Some true)). Qed.
