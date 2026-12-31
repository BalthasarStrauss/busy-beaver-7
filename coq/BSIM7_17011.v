(* BSIM7_17011.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17011) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83023194335083 ops=23486965 p=12 *)
Lemma bsim_17011_00 : halts (TM_from_str "1RB1LA_0RC1LG_1LD0RG_1RE---_1LA1RF_0RD1RG_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23486981). vm_cast_no_check (eq_refl (Some true)). Qed.
