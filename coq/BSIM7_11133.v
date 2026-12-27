(* BSIM7_11133.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11133) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=2863401593315 ops=38896930 p=8 *)
Lemma bsim_11133_00 : halts (TM_from_str "1RB0LC_0RC0RA_0LD0RA_1LE0RB_0LF1LF_1LA1RG_0LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38896946). vm_cast_no_check (eq_refl (Some true)). Qed.
