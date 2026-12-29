(* BSIM7_4708.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4708) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95893046135 ops=55979773 p=12 *)
Lemma bsim_4708_00 : halts (TM_from_str "1RB0LE_0LC1RA_---1LD_1RB1LD_1RF1LA_1RG0RD_0RB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 55979789). vm_cast_no_check (eq_refl (Some true)). Qed.
