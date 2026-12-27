(* BSIM7_5918.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5918) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5909066945045 ops=21050198 p=9 *)
Lemma bsim_5918_00 : halts (TM_from_str "1RB1RG_1LC1RC_0RD1LD_0RE0LF_1RA1LA_1LD0LF_0RE---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21050214). vm_cast_no_check (eq_refl (Some true)). Qed.
