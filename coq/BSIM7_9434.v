(* BSIM7_9434.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9434) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71735297243933 ops=42404027 p=7 *)
Lemma bsim_9434_00 : halts (TM_from_str "1RB1RE_0LC0RF_1RE0LD_1LB1LG_0RA1RF_0RC0LE_1LB---") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 42404043). vm_cast_no_check (eq_refl (Some true)). Qed.
