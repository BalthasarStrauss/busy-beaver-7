(* BSIM7_16300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39931911619 ops=21212258 p=12 *)
Lemma bsim_16300_00 : halts (TM_from_str "1RB1RB_0RC0RD_0LD1RF_1LE1LC_0RA1LD_1RG1LA_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21212274). vm_cast_no_check (eq_refl (Some true)). Qed.
