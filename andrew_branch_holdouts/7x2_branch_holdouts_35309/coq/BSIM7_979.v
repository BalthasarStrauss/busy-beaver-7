(* BSIM7_979.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 979) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28181313416 ops=1939247 p=12 *)
Lemma bsim_979_00 : halts (TM_from_str "1RB1LF_1LC---_1RB0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28181313418 ops=1939247 p=12 *)
Lemma bsim_979_01 : halts (TM_from_str "1RB1LF_1LC---_1RE0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28181313417 ops=1939247 p=12 *)
Lemma bsim_979_02 : halts (TM_from_str "1RB1LF_1LC---_1RG0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.
