(* BSIM7_1734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=52628942298 ops=25633862 p=12 *)
Lemma bsim_1734_00 : halts (TM_from_str "1RB0RE_0RC1RG_0LD0LG_1LE0RC_1RF1LE_---1LD_1RA1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25633878). vm_cast_no_check (eq_refl (Some true)). Qed.
