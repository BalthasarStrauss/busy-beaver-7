(* BSIM7_5222.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5222) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39000759304444 ops=23926443 p=12 *)
Lemma bsim_5222_00 : halts (TM_from_str "1RB1RC_0RC0LF_1LD1RB_1LD0LE_1LF0LG_0LA0RA_1LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23926459). vm_cast_no_check (eq_refl (Some true)). Qed.
