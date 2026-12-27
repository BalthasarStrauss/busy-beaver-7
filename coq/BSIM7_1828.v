(* BSIM7_1828.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1828) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65161787253 ops=26653816 p=8 *)
Lemma bsim_1828_00 : halts (TM_from_str "1RB1RG_1LC1LE_1RD0LB_0RE1RC_1LB0RF_---1RA_0RA0LG") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26653832). vm_cast_no_check (eq_refl (Some true)). Qed.
