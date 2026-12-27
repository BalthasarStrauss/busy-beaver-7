(* BSIM7_5569.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5569) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=29203601383522 ops=26003966 p=8 *)
Lemma bsim_5569_00 : halts (TM_from_str "1RB0RD_1RC0RB_1LC0LD_1LF0RE_0RC1LG_1LA1LE_1LD---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 26003982). vm_cast_no_check (eq_refl (Some true)). Qed.
