(* BSIM7_13467.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13467) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55960458498406 ops=42144204 p=12 *)
Lemma bsim_13467_00 : halts (TM_from_str "1RB0LD_1RC1LD_1LA1RF_0LA0RE_1LD1RG_0RA0RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42144220). vm_cast_no_check (eq_refl (Some true)). Qed.
