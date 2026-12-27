(* BSIM7_8733.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8733) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56747577244179 ops=40496479 p=8 *)
Lemma bsim_8733_00 : halts (TM_from_str "1RB1LE_1LB0RC_1RD1LA_1LA1RF_0LA0RG_0RG0RD_---0LC") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
