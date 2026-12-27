(* BSIM7_10731.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10731) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=122827579161 ops=44964815 p=12 *)
Lemma bsim_10731_00 : halts (TM_from_str "1RB1RD_1LC0LE_0RA1LB_---1RE_1RG1RF_0RE1LB_0LF1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44964831). vm_cast_no_check (eq_refl (Some true)). Qed.
