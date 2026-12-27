(* BSIM7_9460.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9460) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121168573989 ops=42501472 p=12 *)
Lemma bsim_9460_00 : halts (TM_from_str "1RB0LD_1LC1LG_1RD0LB_0RF1LE_1LD0RA_1RE1RF_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42501488). vm_cast_no_check (eq_refl (Some true)). Qed.
