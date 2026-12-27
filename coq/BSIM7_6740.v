(* BSIM7_6740.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6740) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82566260290477 ops=30515334 p=10 *)
Lemma bsim_6740_00 : halts (TM_from_str "1RB1RA_0RC0RD_1LD0LD_0RE1LA_1RG1LF_0LE0LF_1RC---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 30515350). vm_cast_no_check (eq_refl (Some true)). Qed.
