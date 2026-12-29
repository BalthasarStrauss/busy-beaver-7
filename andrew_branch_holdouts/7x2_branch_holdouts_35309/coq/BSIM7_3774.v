(* BSIM7_3774.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3774) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=37386315900 ops=32425225 p=12 *)
Lemma bsim_3774_00 : halts (TM_from_str "1RB0RB_1LC1RB_1RE0LD_1LB1LG_---0RF_1LE1RA_1RF1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32425241). vm_cast_no_check (eq_refl (Some true)). Qed.
