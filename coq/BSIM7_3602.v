(* BSIM7_3602.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3602) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=531778711386 ops=39133949 p=7 *)
Lemma bsim_3602_00 : halts (TM_from_str "1RB1RA_0RC1LF_1LD0RB_0LD0LE_1RE0LA_1RC1RG_---0RF") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39133965). vm_cast_no_check (eq_refl (Some true)). Qed.
