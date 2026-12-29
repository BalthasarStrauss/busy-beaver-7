(* BSIM7_13675.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13675) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33769442704893 ops=20628500 p=12 *)
Lemma bsim_13675_00 : halts (TM_from_str "1RB0RE_1RC0LB_1LD1LA_0LG1LB_1LC1RF_0RA1RA_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20628516). vm_cast_no_check (eq_refl (Some true)). Qed.
