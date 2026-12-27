(* BSIM7_9527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41048331344060 ops=42639874 p=12 *)
Lemma bsim_9527_00 : halts (TM_from_str "1RB0RC_1RC0RC_1RD1LA_1LE0RG_0LF0LE_1LC1LE_1RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42639890). vm_cast_no_check (eq_refl (Some true)). Qed.
