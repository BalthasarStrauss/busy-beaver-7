(* BSIM7_8185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=233320469740904 ops=38229881 p=12 *)
Lemma bsim_8185_00 : halts (TM_from_str "1RB0LA_1LC0RB_1RF0LD_0LE1RA_0RE1LF_1LG0RA_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 38229897). vm_cast_no_check (eq_refl (Some true)). Qed.
