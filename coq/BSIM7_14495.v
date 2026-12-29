(* BSIM7_14495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117634878259454 ops=20653199 p=12 *)
Lemma bsim_14495_00 : halts (TM_from_str "1RB1LE_1LC0RA_0LG1LD_1RA---_1RE0LF_1RG1LC_1LA0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20653215). vm_cast_no_check (eq_refl (Some true)). Qed.
