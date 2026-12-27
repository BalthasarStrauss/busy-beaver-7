(* BSIM7_7259.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7259) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=106940815682869 ops=25340663 p=12 *)
Lemma bsim_7259_00 : halts (TM_from_str "1RB0LE_1LC1RD_0RB0LB_1LD0RE_1LA1RF_0RA1RG_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25340679). vm_cast_no_check (eq_refl (Some true)). Qed.
