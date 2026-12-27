(* BSIM7_6757.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6757) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=116674347213368 ops=33607601 p=7 *)
Lemma bsim_6757_00 : halts (TM_from_str "1RB0RF_1LC0LD_1RE1LD_0RE1LB_1RA1RB_1RE0RG_---1RD") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 33607617). vm_cast_no_check (eq_refl (Some true)). Qed.
