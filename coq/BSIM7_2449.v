(* BSIM7_2449.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2449) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=7411884036497 ops=33832930 p=8 *)
Lemma bsim_2449_00 : halts (TM_from_str "1RB1RG_0RC---_1LD0RB_1RE0LE_1RA1LF_1RG0LD_0LF1RD") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 33832946). vm_cast_no_check (eq_refl (Some true)). Qed.
