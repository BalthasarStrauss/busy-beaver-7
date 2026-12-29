(* BSIM7_13315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28903247166410 ops=22272586 p=12 *)
Lemma bsim_13315_00 : halts (TM_from_str "1RB---_1LC0LB_1RD0LB_0RF1RE_1RE0RC_1LB0RG_0RC1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22272602). vm_cast_no_check (eq_refl (Some true)). Qed.
