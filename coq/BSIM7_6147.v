(* BSIM7_6147.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6147) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41380091178818 ops=28476962 p=9 *)
Lemma bsim_6147_00 : halts (TM_from_str "1RB0RF_0RC0LF_0LD0RA_1LE---_1LA1LF_0LE1LG_0LA0LC") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28476978). vm_cast_no_check (eq_refl (Some true)). Qed.
