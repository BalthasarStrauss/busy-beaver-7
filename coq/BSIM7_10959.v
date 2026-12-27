(* BSIM7_10959.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10959) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92602195275443 ops=46345159 p=8 *)
Lemma bsim_10959_00 : halts (TM_from_str "1RB0LE_1RC0LA_1RD0RB_1LA1RF_1LB1RD_0RG0RE_---1RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 46345175). vm_cast_no_check (eq_refl (Some true)). Qed.
