(* BSIM7_15535.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15535) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=74042041902 ops=26729330 p=6 *)
Lemma bsim_15535_00 : halts (TM_from_str "1RB1RA_1LC1RD_1LF0LD_0RE0RG_0LB---_1RD0RA_1LB1RG") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26729346). vm_cast_no_check (eq_refl (Some true)). Qed.
