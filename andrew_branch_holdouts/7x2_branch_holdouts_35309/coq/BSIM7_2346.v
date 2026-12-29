(* BSIM7_2346.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2346) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10704681095 ops=14126263 p=8 *)
Lemma bsim_2346_00 : halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE---_0LA0LB_1RG0RE_1RC0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
