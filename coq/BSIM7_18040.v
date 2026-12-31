(* BSIM7_18040.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18040) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1537131841121 ops=20089274 p=12 *)
Lemma bsim_18040_00 : halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LC1LE_0RA1RB_1RG1RA_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20089290). vm_cast_no_check (eq_refl (Some true)). Qed.
