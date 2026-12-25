(* BSIM7_281.v — 2 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=631044722751012 ops=57758448 p=10 *)
Lemma bsim_281_00 : halts (TM_from_str "1RB1RA_1LC0LG_0LE1LD_0LB1RE_1RF0LA_0RD1RA_---0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 57758464). vm_cast_no_check (eq_refl (Some true)). Qed.

(* BlockSim72 HALT steps=315464336942065 ops=64037031 p=12 *)
Lemma bsim_281_01 : halts (TM_from_str "1RB1RD_1LC0LB_1RA1LB_0RF0RE_0LA0RC_1RA1RG_---0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 64037047). vm_cast_no_check (eq_refl (Some true)). Qed.
