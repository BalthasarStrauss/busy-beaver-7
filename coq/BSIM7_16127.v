(* BSIM7_16127.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16127) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=140737425445472 ops=20322167 p=10 *)
Lemma bsim_16127_00 : halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LB1RB_1RF0RF_0RA0RE_---0LD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 20322183). vm_cast_no_check (eq_refl (Some true)). Qed.
