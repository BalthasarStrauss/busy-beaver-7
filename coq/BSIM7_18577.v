(* BSIM7_18577.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18577) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45846219559367 ops=23627499 p=10 *)
Lemma bsim_18577_00 : halts (TM_from_str "1RB1LD_1RC0RE_1LD1RG_1RF0LE_1LD1RC_---0RA_1RF0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 23627515). vm_cast_no_check (eq_refl (Some true)). Qed.
