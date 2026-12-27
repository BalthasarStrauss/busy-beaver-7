(* BSIM7_10349.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10349) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=328852934710 ops=44080916 p=12 *)
Lemma bsim_10349_00 : halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LB1LC_1RF1RA_---1RG_0RD1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44080932). vm_cast_no_check (eq_refl (Some true)). Qed.
