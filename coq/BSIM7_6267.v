(* BSIM7_6267.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6267) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=136244946320364 ops=21411725 p=12 *)
Lemma bsim_6267_00 : halts (TM_from_str "1RB---_0RC0RF_1RD1RE_1LE0LB_0LF0LD_1RG0RA_1RC0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21411741). vm_cast_no_check (eq_refl (Some true)). Qed.
