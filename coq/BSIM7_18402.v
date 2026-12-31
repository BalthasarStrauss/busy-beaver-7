(* BSIM7_18402.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18402) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=46518547386 ops=23193424 p=12 *)
Lemma bsim_18402_00 : halts (TM_from_str "1RB0LG_1RC1RA_1LD1RE_0LA1LD_0RB1RF_---0LA_1LA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23193440). vm_cast_no_check (eq_refl (Some true)). Qed.
