(* BSIM7_6155.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6155) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=111252928313090 ops=30384943 p=8 *)
Lemma bsim_6155_00 : halts (TM_from_str "1RB1LB_0RC---_1RD0RG_1LE0LD_0LA0RF_1LD1LF_1LG0RE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 30384959). vm_cast_no_check (eq_refl (Some true)). Qed.
