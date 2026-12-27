(* BSIM7_8611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7149798809568 ops=32296247 p=12 *)
Lemma bsim_8611_00 : halts (TM_from_str "1RB1LC_0RC1RG_0LD0LE_0LE---_1LF0RB_1LA1LE_0RE1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32296263). vm_cast_no_check (eq_refl (Some true)). Qed.
