(* BSIM7_7588.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7588) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10069888060136626 ops=396015786 p=12 *)
Lemma bsim_7588_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1LA_1LE1LG_1RF0RA_1LE0LC_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 396015802). vm_cast_no_check (eq_refl (Some true)). Qed.
