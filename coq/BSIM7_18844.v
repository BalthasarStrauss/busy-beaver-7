(* BSIM7_18844.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18844) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=280047000352214 ops=25135987 p=12 *)
Lemma bsim_18844_00 : halts (TM_from_str "1RB0RF_0LC1RG_1RA1LD_1RE1LB_---1RF_0RC0LA_0RE1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25136003). vm_cast_no_check (eq_refl (Some true)). Qed.
