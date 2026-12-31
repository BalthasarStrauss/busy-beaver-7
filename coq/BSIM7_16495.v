(* BSIM7_16495.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16495) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19008678583905 ops=22020456 p=12 *)
Lemma bsim_16495_00 : halts (TM_from_str "1RB1LG_0LC1RB_1LE0LD_1LE0RF_1LA1LC_1RD1RF_1RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22020472). vm_cast_no_check (eq_refl (Some true)). Qed.
