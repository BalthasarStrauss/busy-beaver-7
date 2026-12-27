(* BSIM7_6077.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6077) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45928614690415 ops=20230673 p=12 *)
Lemma bsim_6077_00 : halts (TM_from_str "1RB0LD_1RC---_0LA1RF_0RF1LE_0RA0RC_1LC1RG_0RF1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20230689). vm_cast_no_check (eq_refl (Some true)). Qed.
