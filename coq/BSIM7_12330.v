(* BSIM7_12330.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12330) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41338974544 ops=29018266 p=8 *)
Lemma bsim_12330_00 : halts (TM_from_str "1RB0RF_1LC1RG_1RF0LD_0LE1LC_0LB0LF_1RA0RC_0RE---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 29018282). vm_cast_no_check (eq_refl (Some true)). Qed.
