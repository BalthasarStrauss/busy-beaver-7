(* BSIM7_6198.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6198) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=211106475817519 ops=37574280 p=12 *)
Lemma bsim_6198_00 : halts (TM_from_str "1RB1LE_1RC1RB_1RD0RF_0LE0RE_0LA1LD_1LE0RG_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37574296). vm_cast_no_check (eq_refl (Some true)). Qed.
