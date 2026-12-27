(* BSIM7_11355.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11355) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89660304554 ops=47007534 p=12 *)
Lemma bsim_11355_00 : halts (TM_from_str "1RB0LB_1LC1RB_---1LD_1LE0RF_1LA1LD_0LG1RD_1LG1LE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007550). vm_cast_no_check (eq_refl (Some true)). Qed.
