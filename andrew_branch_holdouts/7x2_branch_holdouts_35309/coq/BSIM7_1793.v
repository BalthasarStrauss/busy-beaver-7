(* BSIM7_1793.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1793) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10361901074 ops=5774948 p=6 *)
Lemma bsim_1793_00 : halts (TM_from_str "1RB1RF_1LC1RE_1LA0LD_1LE---_0RA0LE_1RG1RA_0RC0RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 5774964). vm_cast_no_check (eq_refl (Some true)). Qed.
