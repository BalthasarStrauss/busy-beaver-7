(* BSIM7_5711.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5711) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=351843913828281 ops=36313522 p=10 *)
Lemma bsim_5711_00 : halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0LA_1RD---_1LB1RG_1RB0RF") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36313538). vm_cast_no_check (eq_refl (Some true)). Qed.
