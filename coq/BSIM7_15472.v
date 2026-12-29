(* BSIM7_15472.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15472) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19008678583902 ops=22020456 p=12 *)
Lemma bsim_15472_00 : halts (TM_from_str "1RB0LF_1RC1RE_1LD1RG_0RE1LD_1RB0RA_1LA1LF_1LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22020472). vm_cast_no_check (eq_refl (Some true)). Qed.
