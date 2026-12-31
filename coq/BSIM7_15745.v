(* BSIM7_15745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=148250788188 ops=27322556 p=12 *)
Lemma bsim_15745_00 : halts (TM_from_str "1RB0RC_1LC1LE_0LE0LD_1LB---_1LA0RF_1RG1RF_1LG0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27322572). vm_cast_no_check (eq_refl (Some true)). Qed.
