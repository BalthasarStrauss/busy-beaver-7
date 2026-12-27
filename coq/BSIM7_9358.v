(* BSIM7_9358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45225480102091 ops=42036333 p=12 *)
Lemma bsim_9358_00 : halts (TM_from_str "1RB1LB_1RC1LD_1LA0LC_1RE1RF_---0RB_0LB0RG_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42036349). vm_cast_no_check (eq_refl (Some true)). Qed.
