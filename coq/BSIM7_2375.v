(* BSIM7_2375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64422461321 ops=32984828 p=12 *)
Lemma bsim_2375_00 : halts (TM_from_str "1RB0LE_1LC1RA_1RG1LD_0LE1LC_1LF1LA_0RD1RF_---0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32984844). vm_cast_no_check (eq_refl (Some true)). Qed.
