(* BSIM7_3576.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3576) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=102464724000659 ops=35073017 p=12 *)
Lemma bsim_3576_00 : halts (TM_from_str "1RB0LE_1RC0RF_0RD1RF_1RE1RB_1LA0LE_1RB1RG_0RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35073033). vm_cast_no_check (eq_refl (Some true)). Qed.
