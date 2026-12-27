(* BSIM7_6928.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6928) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=115569219737545 ops=20147017 p=12 *)
Lemma bsim_6928_00 : halts (TM_from_str "1RB0RF_1LC1RD_1LG0LD_1RE1LA_1RA1RD_1RD0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20147033). vm_cast_no_check (eq_refl (Some true)). Qed.
