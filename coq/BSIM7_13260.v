(* BSIM7_13260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=225513413867 ops=39495042 p=12 *)
Lemma bsim_13260_00 : halts (TM_from_str "1RB1LE_1RC1RB_1LD0LA_1LF0RE_1LA0RC_1LG0LA_---0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39495058). vm_cast_no_check (eq_refl (Some true)). Qed.
