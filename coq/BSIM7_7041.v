(* BSIM7_7041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7041) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=107557966650940 ops=34342108 p=7 *)
Lemma bsim_7041_00 : halts (TM_from_str "1RB1RF_1LC0RD_0RA1LA_0LG1RE_1RB---_0LD0LF_0RC0RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 34342124). vm_cast_no_check (eq_refl (Some true)). Qed.
