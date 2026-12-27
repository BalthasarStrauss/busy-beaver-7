(* BSIM7_10097.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10097) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78540401828354 ops=25744479 p=12 *)
Lemma bsim_10097_00 : halts (TM_from_str "1RB1LE_0RC0RB_1RD1LA_1LE0RC_0LG0LF_0LG---_1LA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25744495). vm_cast_no_check (eq_refl (Some true)). Qed.
