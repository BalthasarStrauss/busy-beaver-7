(* BSIM7_11726.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11726) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1964444516085 ops=23798796 p=8 *)
Lemma bsim_11726_00 : halts (TM_from_str "1RB0LB_1LC0RE_0LE1RD_0LF1LA_1RF0LG_1RB0RF_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23798812). vm_cast_no_check (eq_refl (Some true)). Qed.
