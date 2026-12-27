(* BSIM7_11009.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11009) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19520023577251 ops=20420379 p=12 *)
Lemma bsim_11009_00 : halts (TM_from_str "1RB1RD_1LC1RG_1LD0LC_1RE0LC_0RF0LA_0RA1RF_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20420395). vm_cast_no_check (eq_refl (Some true)). Qed.
