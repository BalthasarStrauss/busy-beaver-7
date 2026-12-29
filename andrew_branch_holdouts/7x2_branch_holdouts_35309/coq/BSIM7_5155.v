(* BSIM7_5155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=248994633709 ops=82332069 p=6 *)
Lemma bsim_5155_00 : halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_0RE0LD_0LC1RF_0RB1RG_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 82332085). vm_cast_no_check (eq_refl (Some true)). Qed.
