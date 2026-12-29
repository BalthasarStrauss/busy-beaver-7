(* BSIM7_14625.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14625) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=4867886908097 ops=25520473 p=12 *)
Lemma bsim_14625_00 : halts (TM_from_str "1RB1LE_1LB0LC_1LD0LG_1RE1LF_0LA0RD_0RE---_1LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25520489). vm_cast_no_check (eq_refl (Some true)). Qed.
