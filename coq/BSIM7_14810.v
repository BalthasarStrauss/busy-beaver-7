(* BSIM7_14810.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14810) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6263285243510 ops=25941206 p=12 *)
Lemma bsim_14810_00 : halts (TM_from_str "1RB---_0RC0RA_1LD0RB_1RE0LD_0RG1RF_1RC1RE_0LC1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25941222). vm_cast_no_check (eq_refl (Some true)). Qed.
