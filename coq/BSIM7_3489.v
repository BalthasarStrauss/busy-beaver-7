(* BSIM7_3489.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3489) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23304071586896 ops=23058670 p=8 *)
Lemma bsim_3489_00 : halts (TM_from_str "1RB0RE_1LC1RG_0RE0LD_0LC1LD_0LF1RA_1RG---_1LG1RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23058686). vm_cast_no_check (eq_refl (Some true)). Qed.
