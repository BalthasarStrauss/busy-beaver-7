(* BSIM7_12845.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12845) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70528675967219 ops=29471573 p=12 *)
Lemma bsim_12845_00 : halts (TM_from_str "1RB---_0RC0RA_1RD0LA_1LE0RG_0LF0LE_0RG1RD_1LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29471589). vm_cast_no_check (eq_refl (Some true)). Qed.
