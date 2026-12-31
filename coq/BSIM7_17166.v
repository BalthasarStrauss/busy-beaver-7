(* BSIM7_17166.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17166) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23753151201 ops=23891997 p=12 *)
Lemma bsim_17166_00 : halts (TM_from_str "1RB0LG_1RC0RA_0RD1RA_1LE0RD_1RE1LF_---0LA_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23892013). vm_cast_no_check (eq_refl (Some true)). Qed.
