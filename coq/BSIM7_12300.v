(* BSIM7_12300.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12300) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44462155617 ops=26010281 p=6 *)
Lemma bsim_12300_00 : halts (TM_from_str "1RB0RA_1LC1RA_0RF0LD_0RE0LD_0LB0RF_1RE1RG_0RE---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26010297). vm_cast_no_check (eq_refl (Some true)). Qed.
