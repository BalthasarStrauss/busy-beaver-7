(* BSIM7_18526.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18526) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=48965871853 ops=20907991 p=12 *)
Lemma bsim_18526_00 : halts (TM_from_str "1RB1RA_0LC1RA_1LA1LD_0RE1RF_1RF1LB_1LG0RE_---1LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20908007). vm_cast_no_check (eq_refl (Some true)). Qed.
