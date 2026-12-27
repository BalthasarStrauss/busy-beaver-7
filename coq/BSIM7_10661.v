(* BSIM7_10661.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10661) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1410717135738 ops=37040297 p=8 *)
Lemma bsim_10661_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD0RG_0RE---_1LA1LE_1RG0RA_1RE0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 37040313). vm_cast_no_check (eq_refl (Some true)). Qed.
