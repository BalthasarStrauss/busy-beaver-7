(* BSIM7_7169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=38055777883911 ops=30724248 p=12 *)
Lemma bsim_7169_00 : halts (TM_from_str "1RB1RA_1RC0RD_1LD---_1LE1LD_1RF0LD_0RA1RG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30724264). vm_cast_no_check (eq_refl (Some true)). Qed.
