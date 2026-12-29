(* BSIM7_4169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12050818063 ops=47091993 p=12 *)
Lemma bsim_4169_00 : halts (TM_from_str "1RB0RE_1LC1RF_0RF1LD_0LE1LB_1RA0LG_0RA1RE_---0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47092009). vm_cast_no_check (eq_refl (Some true)). Qed.
