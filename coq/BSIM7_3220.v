(* BSIM7_3220.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3220) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13764249605313 ops=25395127 p=12 *)
Lemma bsim_3220_00 : halts (TM_from_str "1RB0RB_1RC0LE_0LD1RF_1RA1LB_0LB1LE_1LF1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25395143). vm_cast_no_check (eq_refl (Some true)). Qed.
