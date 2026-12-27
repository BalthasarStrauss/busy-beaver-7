(* BSIM7_5622.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5622) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=118939790518045 ops=32346658 p=12 *)
Lemma bsim_5622_00 : halts (TM_from_str "1RB---_1LB0RC_0RE1RD_1LE0RG_0LF1LE_1RA0LF_0RF1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32346674). vm_cast_no_check (eq_refl (Some true)). Qed.
