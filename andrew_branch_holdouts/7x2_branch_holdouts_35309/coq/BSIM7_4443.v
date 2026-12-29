(* BSIM7_4443.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4443) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=59734367790 ops=54137360 p=12 *)
Lemma bsim_4443_00 : halts (TM_from_str "1RB---_1RC0RD_0LD1RG_1LE1RD_0LD0LF_1RB1LF_0LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 54137376). vm_cast_no_check (eq_refl (Some true)). Qed.
