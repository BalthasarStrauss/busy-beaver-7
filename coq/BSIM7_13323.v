(* BSIM7_13323.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13323) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18531638218167 ops=22810153 p=10 *)
Lemma bsim_13323_00 : halts (TM_from_str "1RB---_1RC1RD_1RD1RG_0RE0LE_1LF1RA_1LG0LF_0RB0RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22810169). vm_cast_no_check (eq_refl (Some true)). Qed.
