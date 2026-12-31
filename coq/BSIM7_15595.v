(* BSIM7_15595.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15595) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=836726978248 ops=26650397 p=8 *)
Lemma bsim_15595_00 : halts (TM_from_str "1RB0RF_1LC0LE_1LD0LB_1RE0LG_0LA1RE_1RA0RF_0LF---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26650413). vm_cast_no_check (eq_refl (Some true)). Qed.
