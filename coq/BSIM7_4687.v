(* BSIM7_4687.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4687) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=60751628772 ops=28786992 p=12 *)
Lemma bsim_4687_00 : halts (TM_from_str "1RB1RG_0LC0LD_0RD0LD_1LE1RC_1LF1LD_1RA1LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28787008). vm_cast_no_check (eq_refl (Some true)). Qed.
