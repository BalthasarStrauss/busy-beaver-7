(* BSIM7_18036.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18036) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41460092368 ops=21637809 p=12 *)
Lemma bsim_18036_00 : halts (TM_from_str "1RB1RD_1LC1RE_0LD1LC_1RA1LF_1RG1RD_1RF0RC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21637825). vm_cast_no_check (eq_refl (Some true)). Qed.
