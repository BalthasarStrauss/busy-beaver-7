(* BSIM7_8596.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8596) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34220859994 ops=29974433 p=6 *)
Lemma bsim_8596_00 : halts (TM_from_str "1RB1LE_0RC---_1LD1RF_1RA0RF_1LG1LF_1RD0LA_0RD1LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 29974449). vm_cast_no_check (eq_refl (Some true)). Qed.
