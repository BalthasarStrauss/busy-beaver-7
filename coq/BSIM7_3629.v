(* BSIM7_3629.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3629) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=83400114889821 ops=39891678 p=12 *)
Lemma bsim_3629_00 : halts (TM_from_str "1RB1LC_1LA1LF_1LD1LE_0RE1LC_1RG0LB_---1RG_0LD0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 39891694). vm_cast_no_check (eq_refl (Some true)). Qed.
