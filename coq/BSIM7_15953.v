(* BSIM7_15953.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15953) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13275049235163 ops=20278282 p=12 *)
Lemma bsim_15953_00 : halts (TM_from_str "1RB0RA_1LC0RF_0LF1RD_0RE1LD_---0LB_1RG0LF_1RA0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20278298). vm_cast_no_check (eq_refl (Some true)). Qed.
