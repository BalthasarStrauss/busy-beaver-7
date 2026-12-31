(* BSIM7_16656.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16656) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18399829108006 ops=22723004 p=10 *)
Lemma bsim_16656_00 : halts (TM_from_str "1RB0LC_1RC1RA_0RD0LF_0LE0RA_1LA1LG_1LD0LD_---0LF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22723020). vm_cast_no_check (eq_refl (Some true)). Qed.
