(* BSIM7_1202.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1202) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=8590868478001 ops=21201828 p=12 *)
Lemma bsim_1202_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE0RG_1LA0LD_0LE1RG_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21201844). vm_cast_no_check (eq_refl (Some true)). Qed.
