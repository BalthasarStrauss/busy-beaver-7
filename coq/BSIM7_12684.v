(* BSIM7_12684.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12684) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55874336227858 ops=28723050 p=12 *)
Lemma bsim_12684_00 : halts (TM_from_str "1RB0RA_1LC1RG_1RD1LB_1RA0RE_1LD1RF_0RC1RF_---0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28723066). vm_cast_no_check (eq_refl (Some true)). Qed.
