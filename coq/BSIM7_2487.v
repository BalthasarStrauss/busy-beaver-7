(* BSIM7_2487.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2487) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=31257905533 ops=34300560 p=12 *)
Lemma bsim_2487_00 : halts (TM_from_str "1RB0RG_1LC0LD_0LG1LA_1RE0RD_1RA1RF_0RG---_0LD0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34300576). vm_cast_no_check (eq_refl (Some true)). Qed.
