(* BSIM7_7624.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7624) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54220971660 ops=26166416 p=12 *)
Lemma bsim_7624_00 : halts (TM_from_str "1RB0LD_0RC1RA_1LC1LD_0RE1RF_1RG1LA_0LE1LC_---0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26166432). vm_cast_no_check (eq_refl (Some true)). Qed.
