(* BSIM7_11328.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11328) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=192523958218520 ops=46850248 p=12 *)
Lemma bsim_11328_00 : halts (TM_from_str "1RB0LC_1LA0RD_1LA0RC_1RE0LG_0RA1RF_0RC---_1LD0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46850264). vm_cast_no_check (eq_refl (Some true)). Qed.
