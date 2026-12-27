(* BSIM7_3250.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3250) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84698860861697 ops=30963781 p=12 *)
Lemma bsim_3250_00 : halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1RE---_1LF1LE_0RC0LC_0RB1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30963797). vm_cast_no_check (eq_refl (Some true)). Qed.
