(* BSIM7_12603.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12603) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=117491270812100 ops=41138797 p=12 *)
Lemma bsim_12603_00 : halts (TM_from_str "1RB0RF_0RC1LF_1RD---_1LE1LD_1RA0LD_0LG1RG_1RE0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 41138813). vm_cast_no_check (eq_refl (Some true)). Qed.
