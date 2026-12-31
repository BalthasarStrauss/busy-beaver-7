(* BSIM7_17949.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17949) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26269480588496 ops=22502589 p=12 *)
Lemma bsim_17949_00 : halts (TM_from_str "1RB0RB_0RC0LD_1LD0LC_1RE1LC_0RF1LB_---1RG_0RA1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22502605). vm_cast_no_check (eq_refl (Some true)). Qed.
