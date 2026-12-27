(* BSIM7_3214.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3214) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29019046948095 ops=25133298 p=12 *)
Lemma bsim_3214_00 : halts (TM_from_str "1RB0LC_0RC0RG_1RD0RE_1LE1RF_0LA0LE_0LF0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25133314). vm_cast_no_check (eq_refl (Some true)). Qed.
