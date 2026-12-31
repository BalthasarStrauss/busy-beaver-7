(* BSIM7_15861.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15861) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19487767747515 ops=22296263 p=12 *)
Lemma bsim_15861_00 : halts (TM_from_str "1RB0RE_1RC1RA_1RD1RF_1LE1LD_1RB0LD_0RE0RG_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22296279). vm_cast_no_check (eq_refl (Some true)). Qed.
