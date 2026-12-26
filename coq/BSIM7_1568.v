(* BSIM7_1568.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1568) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=949716979176 ops=24412626 p=12 *)
Lemma bsim_1568_00 : halts (TM_from_str "1RB0LF_0RC1RE_1RD0LG_1RE1RG_1LA0RG_0LA0LE_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24412642). vm_cast_no_check (eq_refl (Some true)). Qed.
