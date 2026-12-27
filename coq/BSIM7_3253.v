(* BSIM7_3253.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3253) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52948504744741 ops=31655048 p=12 *)
Lemma bsim_3253_00 : halts (TM_from_str "1RB0LG_0RC1RD_0LD1RD_1RE---_0LF1RA_1LA1RF_1LE0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31655064). vm_cast_no_check (eq_refl (Some true)). Qed.
