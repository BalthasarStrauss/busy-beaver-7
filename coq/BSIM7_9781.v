(* BSIM7_9781.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9781) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35218849387034 ops=42861365 p=12 *)
Lemma bsim_9781_00 : halts (TM_from_str "1RB1RF_1LC0RF_0RE0LD_1LB0LB_0RC0RA_1RA1RG_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42861381). vm_cast_no_check (eq_refl (Some true)). Qed.
