(* BSIM7_13365.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13365) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=44800003422 ops=27485799 p=12 *)
Lemma bsim_13365_00 : halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_0LE0RC_0RA1LE_1RG1LC_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27485815). vm_cast_no_check (eq_refl (Some true)). Qed.
