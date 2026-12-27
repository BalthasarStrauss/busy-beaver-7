(* BSIM7_8311.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8311) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=144002582415707 ops=39073343 p=9 *)
Lemma bsim_8311_00 : halts (TM_from_str "1RB0RG_1LC0LF_0LE0LD_1LC---_1RF0LF_0RA1LB_0RC0RG") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 39073359). vm_cast_no_check (eq_refl (Some true)). Qed.
