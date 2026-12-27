(* BSIM7_1878.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1878) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19319503261 ops=27147031 p=7 *)
Lemma bsim_1878_00 : halts (TM_from_str "1RB---_1LC0RC_1RE0LD_1LE0LG_0LB1RF_1LB1RA_0LD0LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 27147047). vm_cast_no_check (eq_refl (Some true)). Qed.
