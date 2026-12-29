(* BSIM7_3606.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3606) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37291605587873 ops=31540571 p=12 *)
Lemma bsim_3606_00 : halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA0RA_1LD1LF_0LE1LG_0LF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31540587). vm_cast_no_check (eq_refl (Some true)). Qed.
