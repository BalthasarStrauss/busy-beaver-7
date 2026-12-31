(* BSIM7_18543.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18543) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=47656342626053 ops=22931315 p=12 *)
Lemma bsim_18543_00 : halts (TM_from_str "1RB1RD_1LC0RC_1RF0LD_1RE1RA_1LF---_1RG0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22931331). vm_cast_no_check (eq_refl (Some true)). Qed.
