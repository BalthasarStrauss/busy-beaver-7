(* BSIM7_4021.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4021) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45660870512 ops=21371561 p=12 *)
Lemma bsim_4021_00 : halts (TM_from_str "1RB1LB_1LC1RE_1RA1LD_0LC0LA_0RF0RC_---0RG_1RE0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21371577). vm_cast_no_check (eq_refl (Some true)). Qed.
