(* BSIM7_17478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15251207724542 ops=22585282 p=12 *)
Lemma bsim_17478_00 : halts (TM_from_str "1RB0RC_1RC1LD_1RD0LF_1RE1RG_1LC---_1LC1LF_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22585298). vm_cast_no_check (eq_refl (Some true)). Qed.
