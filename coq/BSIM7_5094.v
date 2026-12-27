(* BSIM7_5094.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5094) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=64313815097027 ops=22157046 p=12 *)
Lemma bsim_5094_00 : halts (TM_from_str "1RB0LD_1RC0RC_1LA0LF_0RA0LE_0LB0LE_0RD1RG_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22157062). vm_cast_no_check (eq_refl (Some true)). Qed.
