(* BSIM7_6281.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6281) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=1826356543220 ops=110097343 p=5 *)
Lemma bsim_6281_00 : halts (TM_from_str "1RB1RC_1RC---_1LD0RC_1LF1LE_1LC0LD_0LA1LG_1LB0LE") c0.
Proof. apply (accel_halts _ 5 (N.to_nat 200000) 110097359). vm_cast_no_check (eq_refl (Some true)). Qed.
