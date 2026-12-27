(* BSIM7_4720.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4720) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=57062040890680 ops=33303949 p=12 *)
Lemma bsim_4720_00 : halts (TM_from_str "1RB0LB_1LC---_1LG1LD_0LE0RE_1RF0LA_1RG0RF_0LE0LD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 33303965). vm_cast_no_check (eq_refl (Some true)). Qed.
