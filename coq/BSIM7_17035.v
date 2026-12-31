(* BSIM7_17035.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17035) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4468629694364 ops=23570710 p=12 *)
Lemma bsim_17035_00 : halts (TM_from_str "1RB0LD_1RC0RB_0LA0RB_0RG1LE_1LF1LC_1RG---_1LG1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23570726). vm_cast_no_check (eq_refl (Some true)). Qed.
