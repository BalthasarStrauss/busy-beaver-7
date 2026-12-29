(* BSIM7_15437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29981802258148 ops=26495990 p=12 *)
Lemma bsim_15437_00 : halts (TM_from_str "1RB---_0RC1LF_1RD1RB_0RE0RF_1LA1RG_1LB0LG_1RA0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26496006). vm_cast_no_check (eq_refl (Some true)). Qed.
