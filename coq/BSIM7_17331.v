(* BSIM7_17331.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17331) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=18299905138 ops=21558890 p=7 *)
Lemma bsim_17331_00 : halts (TM_from_str "1RB---_1LC0RF_0LA0RD_1RB1LE_1LD0LG_0RB1LA_0LB1LG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21558906). vm_cast_no_check (eq_refl (Some true)). Qed.
