(* BSIM7_3594.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3594) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=168563479247721 ops=38010808 p=12 *)
Lemma bsim_3594_00 : halts (TM_from_str "1RB1LB_1LC1RF_0LD0RA_0RE0LA_1LD1RA_---0RG_1RD1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38010824). vm_cast_no_check (eq_refl (Some true)). Qed.
