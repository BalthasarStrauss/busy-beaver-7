(* BSIM7_3093.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3093) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=160837469212085 ops=37046485 p=12 *)
Lemma bsim_3093_00 : halts (TM_from_str "1RB1RD_0RC1RD_1LA0RF_1LE1RE_0RG1LF_0RA0LD_---1RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 37046501). vm_cast_no_check (eq_refl (Some true)). Qed.
