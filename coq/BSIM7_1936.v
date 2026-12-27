(* BSIM7_1936.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1936) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78702319706502 ops=28009651 p=12 *)
Lemma bsim_1936_00 : halts (TM_from_str "1RB1LF_1RC1RF_0RD0RB_1LE0RE_0LA0RA_0RG0LD_---1LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28009667). vm_cast_no_check (eq_refl (Some true)). Qed.
