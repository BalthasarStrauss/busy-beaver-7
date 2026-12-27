(* BSIM7_2290.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2290) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=62884617596988 ops=31940934 p=12 *)
Lemma bsim_2290_00 : halts (TM_from_str "1RB1RF_0RC0LE_0LD1RE_1LE0RA_0LA0LD_1RG---_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31940950). vm_cast_no_check (eq_refl (Some true)). Qed.
