(* BSIM7_15942.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15942) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=67991883584776 ops=27798502 p=12 *)
Lemma bsim_15942_00 : halts (TM_from_str "1RB1RG_1LB1RC_1RD0RB_1RE0LD_1LF0RF_1RA1LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27798518). vm_cast_no_check (eq_refl (Some true)). Qed.
