(* BSIM7_12311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54881208925 ops=26770646 p=12 *)
Lemma bsim_12311_00 : halts (TM_from_str "1RB1LD_1RC1RF_1LA1RE_0LA0LB_0RG0RD_0LG1LG_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26770662). vm_cast_no_check (eq_refl (Some true)). Qed.
