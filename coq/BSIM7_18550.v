(* BSIM7_18550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79180677143 ops=23479875 p=12 *)
Lemma bsim_18550_00 : halts (TM_from_str "1RB0LA_1RC0RF_0LD1RA_0RA1LE_0LD1LD_0RD1RG_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23479891). vm_cast_no_check (eq_refl (Some true)). Qed.
