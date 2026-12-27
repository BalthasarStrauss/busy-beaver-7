(* BSIM7_6896.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6896) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1306202589862 ops=33502112 p=9 *)
Lemma bsim_6896_00 : halts (TM_from_str "1RB0LE_1LC1RD_0RB1LB_1RF0LA_1RD1LD_1RB0RG_0RF---") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 33502128). vm_cast_no_check (eq_refl (Some true)). Qed.
