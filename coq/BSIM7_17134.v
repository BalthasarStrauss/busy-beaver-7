(* BSIM7_17134.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17134) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=108271028895356 ops=22054352 p=12 *)
Lemma bsim_17134_00 : halts (TM_from_str "1RB0LA_1RC1RD_0RD1RB_1LE0RF_1LF0RC_1LG1LA_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22054368). vm_cast_no_check (eq_refl (Some true)). Qed.
