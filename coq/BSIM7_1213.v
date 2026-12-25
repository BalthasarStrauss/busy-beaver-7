(* BSIM7_1213.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1213) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=81466920934994 ops=22011510 p=12 *)
Lemma bsim_1213_00 : halts (TM_from_str "1RB0LA_1RC1RF_0RD1RE_1LE1RD_1LA0RC_---0RG_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22011526). vm_cast_no_check (eq_refl (Some true)). Qed.
