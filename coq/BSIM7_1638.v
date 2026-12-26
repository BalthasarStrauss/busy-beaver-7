(* BSIM7_1638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42680908248 ops=21815921 p=12 *)
Lemma bsim_1638_00 : halts (TM_from_str "1RB1LA_0LB1RC_1RD0RF_1LE0LB_0RG0LA_1LA0RE_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815937). vm_cast_no_check (eq_refl (Some true)). Qed.
