(* BSIM7_4359.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4359) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115065590172219 ops=32953057 p=12 *)
Lemma bsim_4359_00 : halts (TM_from_str "1RB1RG_1RC1RA_0RD0RB_1LE1RB_1LE0RF_0LA0LF_1LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32953073). vm_cast_no_check (eq_refl (Some true)). Qed.
