(* BSIM7_4565.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4565) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=54695702211 ops=26550452 p=6 *)
Lemma bsim_4565_00 : halts (TM_from_str "1RB0LB_1LC0RD_0LA1LA_0RA0RE_1LD1RF_0RF0LG_0RC---") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 26550468). vm_cast_no_check (eq_refl (Some true)). Qed.
