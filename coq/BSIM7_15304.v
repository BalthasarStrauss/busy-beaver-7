(* BSIM7_15304.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15304) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44410423834919 ops=21462933 p=12 *)
Lemma bsim_15304_00 : halts (TM_from_str "1RB1LD_1RC0RA_1RD---_1LE0RG_1RB0LF_1LE0LE_1LF0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21462949). vm_cast_no_check (eq_refl (Some true)). Qed.
