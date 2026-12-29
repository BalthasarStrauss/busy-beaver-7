(* BSIM7_13779.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13779) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23203036394741 ops=20573042 p=12 *)
Lemma bsim_13779_00 : halts (TM_from_str "1RB1RE_0RC1RG_1LD0RD_1LA1LE_0RF1LC_---0LC_0RB0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20573058). vm_cast_no_check (eq_refl (Some true)). Qed.
