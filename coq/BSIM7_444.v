(* BSIM7_444.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 444) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1209493999118184 ops=78387971 p=12 *)
Lemma bsim_444_00 : halts (TM_from_str "1RB1LE_0RC1RG_1LD---_0LE0LD_0RG1RF_1LD0RB_1LA1RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 78387987). vm_cast_no_check (eq_refl (Some true)). Qed.
