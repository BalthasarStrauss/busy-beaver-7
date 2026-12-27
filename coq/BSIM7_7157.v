(* BSIM7_7157.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7157) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=16838940064113 ops=29094364 p=12 *)
Lemma bsim_7157_00 : halts (TM_from_str "1RB---_1LC1RB_1RG1LD_1LA0RE_0LF0LE_1RF0RB_1LE1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29094380). vm_cast_no_check (eq_refl (Some true)). Qed.
