(* BSIM7_14887.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14887) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106940815682868 ops=25493597 p=12 *)
Lemma bsim_14887_00 : halts (TM_from_str "1RB0LC_1RC0LE_1LA1RD_1LD0RE_1LB1RF_0RB1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25493613). vm_cast_no_check (eq_refl (Some true)). Qed.
