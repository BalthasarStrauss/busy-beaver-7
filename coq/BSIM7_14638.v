(* BSIM7_14638.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14638) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=3281083372944 ops=25600911 p=10 *)
Lemma bsim_14638_00 : halts (TM_from_str "1RB1RA_1LC0RA_---1LD_1LE0LF_1RA1LE_0LG1LD_1RG1LB") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 25600927). vm_cast_no_check (eq_refl (Some true)). Qed.
