(* BSIM7_10611.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10611) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34546466133398 ops=29582960 p=12 *)
Lemma bsim_10611_00 : halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_1LB1LG_0RE0RA_---0LD_1RC0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29582976). vm_cast_no_check (eq_refl (Some true)). Qed.
