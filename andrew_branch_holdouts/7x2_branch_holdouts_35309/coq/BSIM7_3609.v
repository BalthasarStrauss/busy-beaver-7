(* BSIM7_3609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62397075978 ops=32041005 p=12 *)
Lemma bsim_3609_00 : halts (TM_from_str "1RB---_1RC1LG_1RD1RB_1RE1RG_1LF1LE_0RA0LG_0RC0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32041021). vm_cast_no_check (eq_refl (Some true)). Qed.
