(* BSIM7_13747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=216842566997419 ops=20505246 p=12 *)
Lemma bsim_13747_00 : halts (TM_from_str "1RB1RF_1LC0RB_0LA1LD_1RE0LB_0RD1RA_0LE1LG_---0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20505262). vm_cast_no_check (eq_refl (Some true)). Qed.
