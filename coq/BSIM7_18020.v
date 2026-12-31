(* BSIM7_18020.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18020) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7823378510743 ops=20814176 p=12 *)
Lemma bsim_18020_00 : halts (TM_from_str "1RB1RB_1RC0RG_1RD1RA_1LE1LF_0RA0LD_0LD0RE_0RC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20814192). vm_cast_no_check (eq_refl (Some true)). Qed.
