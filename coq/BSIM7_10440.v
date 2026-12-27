(* BSIM7_10440.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10440) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25729726785 ops=44537959 p=9 *)
Lemma bsim_10440_00 : halts (TM_from_str "1RB0RC_1LC0RE_1RE0LD_0LB---_0RA1LF_0LG1LA_1LA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 44537975). vm_cast_no_check (eq_refl (Some true)). Qed.
