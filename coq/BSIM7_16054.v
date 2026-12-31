(* BSIM7_16054.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16054) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=23634531767283 ops=21297318 p=7 *)
Lemma bsim_16054_00 : halts (TM_from_str "1RB0LE_1RC0LG_1LD0RC_1LG1LA_0LF1RG_0RC---_0LB1RB") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 21297334). vm_cast_no_check (eq_refl (Some true)). Qed.
