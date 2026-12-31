(* BSIM7_16638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62550061934768 ops=22547163 p=12 *)
Lemma bsim_16638_00 : halts (TM_from_str "1RB1LE_1RC0RG_1RD0RB_0LA0RC_0LA1LF_0LD0LG_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22547179). vm_cast_no_check (eq_refl (Some true)). Qed.
