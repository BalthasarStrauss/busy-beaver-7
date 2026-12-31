(* BSIM7_18478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37008034710 ops=20070543 p=12 *)
Lemma bsim_18478_00 : halts (TM_from_str "1RB0RD_1LC1RF_---1RA_1RE1LG_1LF1LG_0RC1LE_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20070559). vm_cast_no_check (eq_refl (Some true)). Qed.
