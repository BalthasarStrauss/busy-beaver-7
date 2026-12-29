(* BSIM7_12241.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12241) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=95041691698 ops=39958905 p=12 *)
Lemma bsim_12241_00 : halts (TM_from_str "1RB1RE_1RC0RG_1RD---_1LE0RF_1LB1LD_1RA1LG_0LF1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39958921). vm_cast_no_check (eq_refl (Some true)). Qed.
