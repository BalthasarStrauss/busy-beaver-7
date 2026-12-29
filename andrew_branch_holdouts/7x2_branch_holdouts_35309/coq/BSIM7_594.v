(* BSIM7_594.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=137445509830 ops=1347647 p=12 *)
Lemma bsim_594_00 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE0LC_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137444461406 ops=1347647 p=12 *)
Lemma bsim_594_01 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1RB_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347663). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=137444461406 ops=1347647 p=12 *)
Lemma bsim_594_02 : halts (TM_from_str "1RB0RF_1LC0RA_1LA0LD_1LE1RE_1LC0LB_1RG1RA_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1347663). vm_cast_no_check (eq_refl (Some true)). Qed.
