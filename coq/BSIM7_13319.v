(* BSIM7_13319.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13319) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134730825856723 ops=22525587 p=12 *)
Lemma bsim_13319_00 : halts (TM_from_str "1RB0LG_1RC0RC_1LD0RC_0LB1LE_0LF1LA_0RA1LF_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22525603). vm_cast_no_check (eq_refl (Some true)). Qed.
