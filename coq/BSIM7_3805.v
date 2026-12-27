(* BSIM7_3805.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3805) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43334383439 ops=24191158 p=12 *)
Lemma bsim_3805_00 : halts (TM_from_str "1RB1RG_1RC1LG_1RD1RE_1LE0RC_0RA0RF_---1LD_1RA0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24191174). vm_cast_no_check (eq_refl (Some true)). Qed.
