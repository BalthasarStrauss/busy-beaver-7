(* BSIM7_1801.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1801) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=224877039604 ops=26285853 p=6 *)
Lemma bsim_1801_00 : halts (TM_from_str "1RB0RC_1LC---_1LF1LD_1RE1LG_1RG1RF_0RE0LC_0RA1LC") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26285869). vm_cast_no_check (eq_refl (Some true)). Qed.
