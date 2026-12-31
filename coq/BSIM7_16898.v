(* BSIM7_16898.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16898) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=70368802898479 ops=20305743 p=12 *)
Lemma bsim_16898_00 : halts (TM_from_str "1RB1RG_1RC0RA_1LD0LE_0RF1RE_1RA1LC_0LA1RD_1RD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20305759). vm_cast_no_check (eq_refl (Some true)). Qed.
