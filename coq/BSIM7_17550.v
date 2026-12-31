(* BSIM7_17550.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17550) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5668278050053 ops=22487804 p=12 *)
Lemma bsim_17550_00 : halts (TM_from_str "1RB1LD_1RC1LE_1LA---_0LE1LC_1LF0LE_1RG0RA_0RF0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22487820). vm_cast_no_check (eq_refl (Some true)). Qed.
