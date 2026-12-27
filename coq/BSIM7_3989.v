(* BSIM7_3989.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3989) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=10678232963625 ops=32104767 p=12 *)
Lemma bsim_3989_00 : halts (TM_from_str "1RB1LB_1LC0RF_---0LD_1LE0LA_1RF0RG_1RD1RE_1RB0LA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32104783). vm_cast_no_check (eq_refl (Some true)). Qed.
