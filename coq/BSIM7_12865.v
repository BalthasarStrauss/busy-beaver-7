(* BSIM7_12865.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12865) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=121965282104180 ops=31677954 p=12 *)
Lemma bsim_12865_00 : halts (TM_from_str "1RB---_1RC0LE_1RD0RA_1LB0RB_1RD0LF_0RD0LG_1LE0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31677970). vm_cast_no_check (eq_refl (Some true)). Qed.
