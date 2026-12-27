(* BSIM7_4478.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4478) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63744645769227 ops=31507406 p=12 *)
Lemma bsim_4478_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LA1LF_1RG---_1RC0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31507422). vm_cast_no_check (eq_refl (Some true)). Qed.
