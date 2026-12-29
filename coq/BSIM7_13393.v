(* BSIM7_13393.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 13393) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63419651319815 ops=31246606 p=9 *)
Lemma bsim_13393_00 : halts (TM_from_str "1RB0LD_0LC0RF_1LG1LD_1LE1LB_1LA1RB_1LC1RD_---0RA") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 31246622). vm_cast_no_check (eq_refl (Some true)). Qed.
