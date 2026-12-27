(* BSIM7_10628.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10628) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21518517084538 ops=31256954 p=12 *)
Lemma bsim_10628_00 : halts (TM_from_str "1RB0LG_1RC0LA_1RD1RB_1LD1RE_0RB1RF_1LG---_1LC1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31256970). vm_cast_no_check (eq_refl (Some true)). Qed.
