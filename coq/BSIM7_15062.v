(* BSIM7_15062.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15062) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7301568597544 ops=24883587 p=12 *)
Lemma bsim_15062_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RE0LD_1LC0LD_0RA0LA_1RC0RD_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24883603). vm_cast_no_check (eq_refl (Some true)). Qed.
