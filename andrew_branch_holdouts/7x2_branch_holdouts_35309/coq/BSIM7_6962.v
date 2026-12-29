(* BSIM7_6962.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6962) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121138446882 ops=231440139 p=4 *)
Lemma bsim_6962_00 : halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB1LE_0LF0LD_1RG1LE_0RA0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 231440155). vm_cast_no_check (eq_refl (Some true)). Qed.
