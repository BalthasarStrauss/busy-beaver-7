(* BSIM7_978.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 978) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28181313416 ops=1939247 p=12 *)
Lemma bsim_978_00 : halts (TM_from_str "1RB1LF_1LC---_0LB0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28181313416 ops=1939247 p=12 *)
Lemma bsim_978_01 : halts (TM_from_str "1RB1LF_1LC---_0RB0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=28181313416 ops=1939247 p=12 *)
Lemma bsim_978_02 : halts (TM_from_str "1RB1LF_1LC---_1LB0LD_1LE0LE_1RF1LG_0LA0RE_0RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 1939263). vm_cast_no_check (eq_refl (Some true)). Qed.
