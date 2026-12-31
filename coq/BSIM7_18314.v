(* BSIM7_18314.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18314) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18361956671828 ops=22697094 p=10 *)
Lemma bsim_18314_00 : halts (TM_from_str "1RB1RD_0RC---_1LD0LG_0RE1RB_1RA0LF_1LG1LE_0RD1LE") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 22697110). vm_cast_no_check (eq_refl (Some true)). Qed.
