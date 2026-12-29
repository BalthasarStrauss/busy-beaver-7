(* BSIM7_14660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=120912154832808 ops=20745036 p=8 *)
Lemma bsim_14660_00 : halts (TM_from_str "1RB1RF_0RC1RG_1LD0LG_0LE0RF_1LF0RC_1RA0LD_1RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20745052). vm_cast_no_check (eq_refl (Some true)). Qed.
