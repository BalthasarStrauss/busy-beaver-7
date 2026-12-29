(* BSIM7_12203.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12203) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111523392282446 ops=37521527 p=12 *)
Lemma bsim_12203_00 : halts (TM_from_str "1RB1LC_1LA0RG_1LD0LE_0RC0LD_0LF---_0LB0RF_0RA0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37521543). vm_cast_no_check (eq_refl (Some true)). Qed.
