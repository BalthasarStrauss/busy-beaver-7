(* BSIM7_2142.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2142) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18294534210894 ops=30367761 p=12 *)
Lemma bsim_2142_00 : halts (TM_from_str "1RB1RG_1LB1RC_0RG1RD_1LE1LF_1RG0RD_1LD0LD_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 30367777). vm_cast_no_check (eq_refl (Some true)). Qed.
