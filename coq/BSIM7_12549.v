(* BSIM7_12549.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12549) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50039917566477 ops=35728424 p=12 *)
Lemma bsim_12549_00 : halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LE1LD_1RA0LD_1RA0RE_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35728440). vm_cast_no_check (eq_refl (Some true)). Qed.
