(* BSIM7_10960.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10960) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=287825723060 ops=46345762 p=12 *)
Lemma bsim_10960_00 : halts (TM_from_str "1RB1RF_1LC---_1RA0LD_1LE0LA_0LB1LD_0RG0RD_1RD1RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 46345778). vm_cast_no_check (eq_refl (Some true)). Qed.
