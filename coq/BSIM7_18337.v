(* BSIM7_18337.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18337) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=53702852328872 ops=22882773 p=12 *)
Lemma bsim_18337_00 : halts (TM_from_str "1RB1RG_1LC0RE_1RD0LC_1LD1RE_0RA0LF_---1LC_1RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22882789). vm_cast_no_check (eq_refl (Some true)). Qed.
