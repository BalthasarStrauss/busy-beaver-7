(* BSIM7_13051.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13051) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63853153426845 ops=32240983 p=12 *)
Lemma bsim_13051_00 : halts (TM_from_str "1RB0RA_1LC1RA_0LD1LC_1LE1LF_0RB0LA_1LG0RE_1RB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32240999). vm_cast_no_check (eq_refl (Some true)). Qed.
