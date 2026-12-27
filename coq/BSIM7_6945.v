(* BSIM7_6945.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6945) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30780215775512 ops=21266923 p=12 *)
Lemma bsim_6945_00 : halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0RE0LA_0LF1LE_1RA0LG_0LB1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21266939). vm_cast_no_check (eq_refl (Some true)). Qed.
