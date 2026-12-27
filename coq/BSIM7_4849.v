(* BSIM7_4849.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4849) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27487864876664 ops=32009476 p=12 *)
Lemma bsim_4849_00 : halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_0LA1LD_1RF0LA_0RC1RC_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32009492). vm_cast_no_check (eq_refl (Some true)). Qed.
