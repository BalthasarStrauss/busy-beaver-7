(* BSIM7_17164.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17164) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=33239024139497 ops=23868903 p=12 *)
Lemma bsim_17164_00 : halts (TM_from_str "1RB1RG_0RC0LF_1LC1RD_1RF0LE_1LF0LD_1RB0RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23868919). vm_cast_no_check (eq_refl (Some true)). Qed.
