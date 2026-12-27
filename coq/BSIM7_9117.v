(* BSIM7_9117.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 9117) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101321549008791 ops=26803979 p=12 *)
Lemma bsim_9117_00 : halts (TM_from_str "1RB0LE_1RC0LD_1RD0LA_1LC1RF_1LA0LE_0RA1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26803995). vm_cast_no_check (eq_refl (Some true)). Qed.
