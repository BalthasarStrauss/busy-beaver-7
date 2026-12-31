(* BSIM7_16941.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16941) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78698966989069 ops=23378894 p=12 *)
Lemma bsim_16941_00 : halts (TM_from_str "1RB1LA_1LC0LE_1RG1LD_1RA0LG_---1LF_1LG0RF_1LB1RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23378910). vm_cast_no_check (eq_refl (Some true)). Qed.
