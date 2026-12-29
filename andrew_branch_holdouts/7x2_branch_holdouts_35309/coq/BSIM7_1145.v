(* BSIM7_1145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=367654773136 ops=2330380 p=12 *)
Lemma bsim_1145_00 : halts (TM_from_str "1RB0RC_1LA0LD_1RE1LB_0LG1LC_---0RF_0RD0RF_1RB0LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 2330396). vm_cast_no_check (eq_refl (Some true)). Qed.
