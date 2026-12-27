(* BSIM7_2480.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2480) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=79148575236757 ops=34196672 p=12 *)
Lemma bsim_2480_00 : halts (TM_from_str "1RB---_1LC1LB_0RD0LC_1LE1RF_0LB1RE_1RG0RC_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34196688). vm_cast_no_check (eq_refl (Some true)). Qed.
