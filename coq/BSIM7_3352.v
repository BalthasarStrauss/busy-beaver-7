(* BSIM7_3352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=109694603711522 ops=38406032 p=12 *)
Lemma bsim_3352_00 : halts (TM_from_str "1RB1RF_0RC1RB_1RD0RE_1LE0RA_0LA0LE_0RG---_0LG0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38406048). vm_cast_no_check (eq_refl (Some true)). Qed.
