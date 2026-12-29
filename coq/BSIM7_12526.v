(* BSIM7_12526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=25282556204004 ops=32430679 p=12 *)
Lemma bsim_12526_00 : halts (TM_from_str "1RB0RE_1LC0RF_0LF1LD_1RE1LG_---0LF_1RA0LF_1LF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32430695). vm_cast_no_check (eq_refl (Some true)). Qed.
