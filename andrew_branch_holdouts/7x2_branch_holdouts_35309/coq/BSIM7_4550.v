(* BSIM7_4550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734357512 ops=54137360 p=12 *)
Lemma bsim_4550_00 : halts (TM_from_str "1RB1LA_1RC0RE_1LD1RG_1LF0LA_1LD1RE_---0LA_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
