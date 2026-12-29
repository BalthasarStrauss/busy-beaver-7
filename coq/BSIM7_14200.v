(* BSIM7_14200.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14200) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68648577641755 ops=24460637 p=12 *)
Lemma bsim_14200_00 : halts (TM_from_str "1RB0LF_0RC---_1RD0RG_1LE0RD_0LA0LB_1LE1LD_1RF0LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24460653). vm_cast_no_check (eq_refl (Some true)). Qed.
