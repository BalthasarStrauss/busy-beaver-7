(* BSIM7_11252.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11252) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=227818145967037 ops=46714688 p=7 *)
Lemma bsim_11252_00 : halts (TM_from_str "1RB1RD_0RC1LA_0LD1RG_1LE1RF_1RA0LE_0RG---_0RD0LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 46714704). vm_cast_no_check (eq_refl (Some true)). Qed.
