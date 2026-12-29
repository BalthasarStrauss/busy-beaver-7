(* BSIM7_6652.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6652) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5559068142782833 ops=175415017 p=12 *)
Lemma bsim_6652_00 : halts (TM_from_str "1RB0RG_1RC0RB_1RD0LC_1LE0LG_---1LF_1RA0LC_1RE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 175415033). vm_cast_no_check (eq_refl (Some true)). Qed.
