(* BSIM7_7145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43196512616 ops=27327573 p=12 *)
Lemma bsim_7145_00 : halts (TM_from_str "1RB0LB_1RC1LC_0RD1LE_1LD0LA_---0LF_1RG1LG_0RG1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27327589). vm_cast_no_check (eq_refl (Some true)). Qed.
