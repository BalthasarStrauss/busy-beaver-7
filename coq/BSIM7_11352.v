(* BSIM7_11352.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11352) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=134439495346 ops=46987511 p=12 *)
Lemma bsim_11352_00 : halts (TM_from_str "1RB1LB_1LC1RF_1RD0RA_0RA1LE_1RA0LD_1RG1RE_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46987527). vm_cast_no_check (eq_refl (Some true)). Qed.
