(* BSIM7_8173.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8173) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=90647365376262 ops=37926119 p=10 *)
Lemma bsim_8173_00 : halts (TM_from_str "1RB1LD_0RC0RB_0LD1RB_0LE---_1RG1RF_1LA0LG_1LF1RD") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 37926135). vm_cast_no_check (eq_refl (Some true)). Qed.
