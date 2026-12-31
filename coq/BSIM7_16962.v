(* BSIM7_16962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=20866250293295 ops=23450863 p=12 *)
Lemma bsim_16962_00 : halts (TM_from_str "1RB0LB_1LA0LC_1LE0RD_1RC0RF_---1LB_1RG1LF_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23450879). vm_cast_no_check (eq_refl (Some true)). Qed.
