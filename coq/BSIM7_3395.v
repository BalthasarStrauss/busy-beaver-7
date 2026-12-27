(* BSIM7_3395.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3395) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=97000268986673 ops=38898282 p=12 *)
Lemma bsim_3395_00 : halts (TM_from_str "1RB1LC_0RC---_1LD1RG_1RE1LG_0RE0RF_1RC1RE_1RA0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38898298). vm_cast_no_check (eq_refl (Some true)). Qed.
