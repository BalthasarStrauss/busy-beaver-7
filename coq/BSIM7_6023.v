(* BSIM7_6023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45733931570911 ops=36405516 p=12 *)
Lemma bsim_6023_00 : halts (TM_from_str "1RB0LA_0RC1RF_1LD1RE_1LA1RG_---0RF_0RC0RD_0LB1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36405532). vm_cast_no_check (eq_refl (Some true)). Qed.
