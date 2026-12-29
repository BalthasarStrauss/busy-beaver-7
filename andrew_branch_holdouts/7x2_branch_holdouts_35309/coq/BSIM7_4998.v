(* BSIM7_4998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=395638085739817 ops=70668036 p=12 *)
Lemma bsim_4998_00 : halts (TM_from_str "1RB0LA_0RC1RG_0LD1RE_1LA0RF_1RD1LA_1LB1RA_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 70668052). vm_cast_no_check (eq_refl (Some true)). Qed.
