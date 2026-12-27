(* BSIM7_1998.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1998) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36312615554442 ops=28805789 p=12 *)
Lemma bsim_1998_00 : halts (TM_from_str "1RB0LF_1RC1LF_1LD1RG_0RF0RE_1RD1LE_1LA0LA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 28805805). vm_cast_no_check (eq_refl (Some true)). Qed.
