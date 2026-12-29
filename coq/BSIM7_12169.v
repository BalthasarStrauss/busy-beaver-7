(* BSIM7_12169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34137006597139 ops=31736206 p=12 *)
Lemma bsim_12169_00 : halts (TM_from_str "1RB0LF_1RC1LE_1LD1RD_0RE1RB_0RF0LF_0LA0RG_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31736222). vm_cast_no_check (eq_refl (Some true)). Qed.
