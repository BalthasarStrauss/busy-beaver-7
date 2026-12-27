(* BSIM7_11260.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11260) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227527593612054 ops=46748514 p=9 *)
Lemma bsim_11260_00 : halts (TM_from_str "1RB0LA_1LC1RG_1LD0LC_1RE0RA_1RF0RE_1LF1RD_0RC---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 46748530). vm_cast_no_check (eq_refl (Some true)). Qed.
