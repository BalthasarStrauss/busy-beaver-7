(* BSIM7_7547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8055910988876851 ops=385773978 p=12 *)
Lemma bsim_7547_00 : halts (TM_from_str "1RB1RD_0RC1RG_1RD0LA_1LE1RF_0LA0LE_0RC0RA_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 385773994). vm_cast_no_check (eq_refl (Some true)). Qed.
