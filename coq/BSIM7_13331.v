(* BSIM7_13331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19418394591315 ops=23472097 p=12 *)
Lemma bsim_13331_00 : halts (TM_from_str "1RB0LA_0RC1RE_1LD1RE_1LA1RG_1RA0RF_1RD1LD_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23472113). vm_cast_no_check (eq_refl (Some true)). Qed.
