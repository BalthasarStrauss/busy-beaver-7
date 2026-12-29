(* BSIM7_14299.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14299) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=72383020040122 ops=24865650 p=12 *)
Lemma bsim_14299_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_1LA0LD_0RF0RG_0RC0LD_1RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24865666). vm_cast_no_check (eq_refl (Some true)). Qed.
