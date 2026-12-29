(* BSIM7_14169.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14169) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64654207259680 ops=24240093 p=10 *)
Lemma bsim_14169_00 : halts (TM_from_str "1RB1LD_1RC0RF_0RD1RG_1LD0LE_1LF0LA_---1RC_1LB1RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 24240109). vm_cast_no_check (eq_refl (Some true)). Qed.
