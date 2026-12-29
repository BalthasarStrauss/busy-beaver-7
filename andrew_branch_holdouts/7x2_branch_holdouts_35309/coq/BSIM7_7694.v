(* BSIM7_7694.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7694) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=92328902999 ops=469344185 p=8 *)
Lemma bsim_7694_00 : halts (TM_from_str "1RB0LA_0RC---_0LD0RF_1LE0RE_1RG0LA_1LD0RA_0RD1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 469344201). vm_cast_no_check (eq_refl (Some true)). Qed.
