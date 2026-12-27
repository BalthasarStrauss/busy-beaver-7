(* BSIM7_7547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68976970836453 ops=24202073 p=12 *)
Lemma bsim_7547_00 : halts (TM_from_str "1RB---_0RC0RG_1RD0RF_1RE1RA_1LC0LE_0LE1LF_0LA1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24202089). vm_cast_no_check (eq_refl (Some true)). Qed.
