(* BSIM7_502.v — 3 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 502) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57998443758 ops=939972 p=10 *)
Lemma bsim_502_00 : halts (TM_from_str "1RB---_1RC0RF_1LD1RG_0LB0LE_1RG1LF_1LC0LA_0RC0RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 939988). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12628157034 ops=954135 p=9 *)
Lemma bsim_502_01 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_0RG1LF_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954151). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=12628157056 ops=954135 p=9 *)
Lemma bsim_502_02 : halts (TM_from_str "1RB0RE_1LC0LF_0LD1LB_1LE0LG_1RA0RE_0RG1RE_0LB---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 954151). vm_cast_no_check (eq_refl (Some true)). Qed.
