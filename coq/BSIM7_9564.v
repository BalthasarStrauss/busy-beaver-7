(* BSIM7_9564.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9564) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=201941263712306 ops=42669131 p=12 *)
Lemma bsim_9564_00 : halts (TM_from_str "1RB1RE_1RC0RG_1RD0LC_1LE1RF_1LF1LC_---0LG_0RA1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 42669147). vm_cast_no_check (eq_refl (Some true)). Qed.
