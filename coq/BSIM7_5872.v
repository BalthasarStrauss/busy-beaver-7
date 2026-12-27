(* BSIM7_5872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63671346185664 ops=36705188 p=10 *)
Lemma bsim_5872_00 : halts (TM_from_str "1RB1LF_0RC1RA_1RD0RA_1LE1RG_0LB0LF_1LE0LF_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36705204). vm_cast_no_check (eq_refl (Some true)). Qed.
