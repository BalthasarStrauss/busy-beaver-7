(* BSIM7_10864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=283692962651658 ops=45666120 p=10 *)
Lemma bsim_10864_00 : halts (TM_from_str "1RB1LE_1LC0RE_1RD0LC_0RA1RA_1RF---_1RD0RG_0LB0RA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45666136). vm_cast_no_check (eq_refl (Some true)). Qed.
