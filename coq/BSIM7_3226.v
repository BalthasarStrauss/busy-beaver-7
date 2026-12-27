(* BSIM7_3226.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3226) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144501652783509 ops=26444532 p=12 *)
Lemma bsim_3226_00 : halts (TM_from_str "1RB0RA_1LC1LB_0LG0LD_0LE1LA_1RF---_1LB0RA_1RE0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26444548). vm_cast_no_check (eq_refl (Some true)). Qed.
