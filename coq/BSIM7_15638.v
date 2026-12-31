(* BSIM7_15638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=21378061958 ops=26961658 p=10 *)
Lemma bsim_15638_00 : halts (TM_from_str "1RB---_0RC0RB_1RD0LD_1RE1RF_1LF1RD_1LG1LE_1LA0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 26961674). vm_cast_no_check (eq_refl (Some true)). Qed.
