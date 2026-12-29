(* BSIM7_7411.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7411) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=27435201696 ops=311610442 p=12 *)
Lemma bsim_7411_00 : halts (TM_from_str "1RB0LE_0RC0RG_1RD0LA_1RE1RA_1LC1RF_1RE0RD_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 311610458). vm_cast_no_check (eq_refl (Some true)). Qed.
