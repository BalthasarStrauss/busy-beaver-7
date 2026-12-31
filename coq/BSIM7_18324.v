(* BSIM7_18324.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18324) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115573296606 ops=22768916 p=12 *)
Lemma bsim_18324_00 : halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_0LE1LD_0RB1LC_1RG1RA_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22768932). vm_cast_no_check (eq_refl (Some true)). Qed.
