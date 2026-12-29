(* BSIM7_6475.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6475) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27005577573 ops=136391085 p=8 *)
Lemma bsim_6475_00 : halts (TM_from_str "1RB0LA_0RC---_0LD0RF_1LE0RE_1RG0LA_1LD1RA_0RD1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 136391101). vm_cast_no_check (eq_refl (Some true)). Qed.
