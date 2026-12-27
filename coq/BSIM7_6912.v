(* BSIM7_6912.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6912) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=93155882602226 ops=35124362 p=7 *)
Lemma bsim_6912_00 : halts (TM_from_str "1RB---_1LC1RG_0LF0LD_0RD0RE_0LB1RA_1RA0LF_0RB1LC") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 35124378). vm_cast_no_check (eq_refl (Some true)). Qed.
