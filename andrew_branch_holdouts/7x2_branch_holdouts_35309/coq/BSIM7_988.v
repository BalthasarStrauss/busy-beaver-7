(* BSIM7_988.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 988) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152930543250 ops=1940262 p=12 *)
Lemma bsim_988_00 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LG_1RF0RE_1LA0RB_1LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940278). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930543246 ops=1940262 p=12 *)
Lemma bsim_988_01 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA1LG_1RF0RE_1LA0RB_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940278). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=152930543266 ops=1940264 p=12 *)
Lemma bsim_988_02 : halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_1RA0LG_1RF0RE_1LA0RB_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1940280). vm_cast_no_check (eq_refl (Some true)). Qed.
