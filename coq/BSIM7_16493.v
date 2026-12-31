(* BSIM7_16493.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16493) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19546903675163 ops=22019353 p=12 *)
Lemma bsim_16493_00 : halts (TM_from_str "1RB0LE_0RC1RF_1RD1LG_1LE1RB_1LA0LE_0RG---_1RD1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22019369). vm_cast_no_check (eq_refl (Some true)). Qed.
