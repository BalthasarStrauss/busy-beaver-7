(* BSIM7_517.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 517) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10704681096 ops=14126263 p=8 *)
Lemma bsim_517_00 : halts (TM_from_str "1RB1LE_0RC0RF_1LD0RA_1LE0LG_0LA0LB_1RC0RE_0LG---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 14126279). vm_cast_no_check (eq_refl (Some true)). Qed.
