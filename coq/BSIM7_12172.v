(* BSIM7_12172.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12172) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=14135066129448 ops=31973811 p=8 *)
Lemma bsim_12172_00 : halts (TM_from_str "1RB1RG_1RC0RE_1LD---_1RF0LE_1RG1LD_1RA0LF_0RA1RF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 31973827). vm_cast_no_check (eq_refl (Some true)). Qed.
