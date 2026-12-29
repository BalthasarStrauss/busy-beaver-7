(* BSIM7_041.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 41) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=12050818100 ops=47092934 p=12 *)
Lemma bsim_041_00 : halts (TM_from_str "1RB1LC_0LC1RF_0LE1LD_1LE0RG_1LA1LG_0RD1RA_---0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47092950). vm_cast_no_check (eq_refl (Some true)). Qed.
