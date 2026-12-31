(* BSIM7_18230.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18230) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=28903262372496 ops=22272590 p=12 *)
Lemma bsim_18230_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD0RF_1LA0LD_1RE0RA_0RA1RG_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22272606). vm_cast_no_check (eq_refl (Some true)). Qed.
