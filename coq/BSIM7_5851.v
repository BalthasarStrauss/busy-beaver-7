(* BSIM7_5851.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5851) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=179718663613696 ops=36317606 p=12 *)
Lemma bsim_5851_00 : halts (TM_from_str "1RB1RE_1LC0RC_---1LD_1RA0LD_1LA0RF_1RD1RG_1RB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36317622). vm_cast_no_check (eq_refl (Some true)). Qed.
