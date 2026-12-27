(* BSIM7_2177.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2177) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=51081224053191 ops=30718266 p=12 *)
Lemma bsim_2177_00 : halts (TM_from_str "1RB0RA_1LC1RF_1RA1LD_0LE0LG_1LC1RG_---1LA_1LG0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30718282). vm_cast_no_check (eq_refl (Some true)). Qed.
