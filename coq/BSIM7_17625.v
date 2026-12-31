(* BSIM7_17625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10500168359476 ops=20844384 p=12 *)
Lemma bsim_17625_00 : halts (TM_from_str "1RB1RA_0LC0RA_0LG1LD_1LE0LF_1RB0LA_1LC1LB_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20844400). vm_cast_no_check (eq_refl (Some true)). Qed.
