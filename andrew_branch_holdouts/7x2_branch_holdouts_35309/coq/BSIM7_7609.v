(* BSIM7_7609.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7609) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6041933589879158 ops=401478048 p=12 *)
Lemma bsim_7609_00 : halts (TM_from_str "1RB1LF_0RC0RB_1RD1RB_0LE---_0LA1LE_1LE1LG_0LF1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 401478064). vm_cast_no_check (eq_refl (Some true)). Qed.
