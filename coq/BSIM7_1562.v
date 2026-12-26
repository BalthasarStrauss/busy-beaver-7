(* BSIM7_1562.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1562) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=39026092060 ops=23774853 p=12 *)
Lemma bsim_1562_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RD1LB_---1RE_1RD1RF_0LB1RG_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23774869). vm_cast_no_check (eq_refl (Some true)). Qed.
