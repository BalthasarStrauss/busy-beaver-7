(* BSIM7_13964.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13964) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14177500106625 ops=21521823 p=8 *)
Lemma bsim_13964_00 : halts (TM_from_str "1RB1LE_0RC1RF_1RD0LA_1LA0RG_1LA1RC_1RA0RB_---1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 21521839). vm_cast_no_check (eq_refl (Some true)). Qed.
