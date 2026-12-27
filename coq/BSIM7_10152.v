(* BSIM7_10152.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10152) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19153984715670 ops=33436033 p=12 *)
Lemma bsim_10152_00 : halts (TM_from_str "1RB1RF_1LC1RA_1LD1LC_1RD1LE_0LG1LA_1RA0RA_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33436049). vm_cast_no_check (eq_refl (Some true)). Qed.
