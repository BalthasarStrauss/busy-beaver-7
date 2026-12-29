(* BSIM7_12660.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12660) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=34946392507 ops=26232625 p=12 *)
Lemma bsim_12660_00 : halts (TM_from_str "1RB0LE_1LC1RA_1LE0RD_---1LB_0RF1LA_1RG1RD_0LD0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26232641). vm_cast_no_check (eq_refl (Some true)). Qed.
