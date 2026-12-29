(* BSIM7_13968.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13968) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=32017282174 ops=21712511 p=12 *)
Lemma bsim_13968_00 : halts (TM_from_str "1RB1RD_0LC1RF_1RD1LC_1RA0LE_0RC1LD_0RB1RG_---1LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21712527). vm_cast_no_check (eq_refl (Some true)). Qed.
