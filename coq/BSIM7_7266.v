(* BSIM7_7266.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7266) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=75577312996152 ops=26519231 p=12 *)
Lemma bsim_7266_00 : halts (TM_from_str "1RB0RF_1LC0RE_1RA1RD_1RG1LE_1RB0LF_1RC1LF_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26519247). vm_cast_no_check (eq_refl (Some true)). Qed.
