(* BSIM7_2417.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2417) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=19530436238122 ops=33402126 p=12 *)
Lemma bsim_2417_00 : halts (TM_from_str "1RB1LE_1RC0RC_1LD1RF_0LA0RA_0LD0LG_0LD0LD_1LA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33402142). vm_cast_no_check (eq_refl (Some true)). Qed.
