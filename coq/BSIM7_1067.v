(* BSIM7_1067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=71416388471 ops=20008647 p=12 *)
Lemma bsim_1067_00 : halts (TM_from_str "1RB0LC_1LC1RA_1LA0LD_1LC1RE_0RF---_1RG1RC_0RA1RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20008663). vm_cast_no_check (eq_refl (Some true)). Qed.
