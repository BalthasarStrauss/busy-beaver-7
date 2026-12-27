(* BSIM7_7779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30988284252457 ops=30331686 p=12 *)
Lemma bsim_7779_00 : halts (TM_from_str "1RB0RE_0RC1RF_1LD0RF_1LE0RC_1RB0LD_0LG1RA_---0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30331702). vm_cast_no_check (eq_refl (Some true)). Qed.
