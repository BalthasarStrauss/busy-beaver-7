(* BSIM7_18068.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 18068) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63974788909 ops=21815942 p=12 *)
Lemma bsim_18068_00 : halts (TM_from_str "1RB0RF_1LC1LF_0RG0LD_1RE1LD_1RB1RA_1LD0RC_---1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815958). vm_cast_no_check (eq_refl (Some true)). Qed.
