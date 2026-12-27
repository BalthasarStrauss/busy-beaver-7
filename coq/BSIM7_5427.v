(* BSIM7_5427.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5427) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=30988284252456 ops=30331686 p=12 *)
Lemma bsim_5427_00 : halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0RC_0LA1RF_1RB0RA_---1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30331702). vm_cast_no_check (eq_refl (Some true)). Qed.
