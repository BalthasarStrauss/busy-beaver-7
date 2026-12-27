(* BSIM7_4485.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4485) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=84698886892141 ops=32643124 p=12 *)
Lemma bsim_4485_00 : halts (TM_from_str "1RB1RE_1LC---_1LD1LC_0RA0LA_1RG0RF_0RG1RF_1RA0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32643140). vm_cast_no_check (eq_refl (Some true)). Qed.
