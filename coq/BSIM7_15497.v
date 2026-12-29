(* BSIM7_15497.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15497) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=65101305436384 ops=26396996 p=12 *)
Lemma bsim_15497_00 : halts (TM_from_str "1RB1LA_1RC1LB_1LD0LG_1RE0LD_1RF0RE_1LA1RE_---1LC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26397012). vm_cast_no_check (eq_refl (Some true)). Qed.
