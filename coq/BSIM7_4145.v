(* BSIM7_4145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47916708958361 ops=20122919 p=12 *)
Lemma bsim_4145_00 : halts (TM_from_str "1RB---_0RC1RG_1LD0RF_0RE0LD_1LC1RE_0LG1RC_1RA1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20122935). vm_cast_no_check (eq_refl (Some true)). Qed.
