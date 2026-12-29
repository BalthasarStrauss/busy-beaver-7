(* BSIM7_1981.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1981) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3164340689325 ops=7956288 p=12 *)
Lemma bsim_1981_00 : halts (TM_from_str "1RB1LF_0RC0RB_1LD1RB_0RE---_0LA1LE_1RE0LG_0LF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 7956304). vm_cast_no_check (eq_refl (Some true)). Qed.
