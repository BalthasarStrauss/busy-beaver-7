(* BSIM7_11358.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11358) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89671642177 ops=47007534 p=12 *)
Lemma bsim_11358_00 : halts (TM_from_str "1RB0LB_1LC1RB_1LG1LD_1LE0RF_1LA1LD_0LC1RD_---0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 47007550). vm_cast_no_check (eq_refl (Some true)). Qed.
