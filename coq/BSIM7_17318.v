(* BSIM7_17318.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17318) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21999147071153 ops=20927000 p=12 *)
Lemma bsim_17318_00 : halts (TM_from_str "1RB1LE_0RC0RB_0RD0LF_0RE1RD_1RF0LE_1LA1LG_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 20927016). vm_cast_no_check (eq_refl (Some true)). Qed.
