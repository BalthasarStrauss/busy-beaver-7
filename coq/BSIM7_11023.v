(* BSIM7_11023.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11023) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26371211027094 ops=21837487 p=12 *)
Lemma bsim_11023_00 : halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0RA1RG_0RF---_1RD0RA_0RF0LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21837503). vm_cast_no_check (eq_refl (Some true)). Qed.
