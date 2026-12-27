(* BSIM7_9735.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9735) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=256660599160 ops=42735059 p=12 *)
Lemma bsim_9735_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LA0LD_1RE1RA_0RB1LF_1LD1RG_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42735075). vm_cast_no_check (eq_refl (Some true)). Qed.
