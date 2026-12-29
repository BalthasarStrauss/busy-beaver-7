(* BSIM7_12794.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12794) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=13332886992846 ops=23422991 p=8 *)
Lemma bsim_12794_00 : halts (TM_from_str "1RB---_1LC0LD_0LF0RD_1RC0RE_1LB0LA_1LG1LD_1LD0LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 23423007). vm_cast_no_check (eq_refl (Some true)). Qed.
