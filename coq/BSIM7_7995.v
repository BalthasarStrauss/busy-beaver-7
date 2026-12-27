(* BSIM7_7995.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7995) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=42742595677 ops=21840522 p=12 *)
Lemma bsim_7995_00 : halts (TM_from_str "1RB1LA_0RC1RF_0LD0LA_0RE0RC_1LE1RC_1RG0RD_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21840538). vm_cast_no_check (eq_refl (Some true)). Qed.
