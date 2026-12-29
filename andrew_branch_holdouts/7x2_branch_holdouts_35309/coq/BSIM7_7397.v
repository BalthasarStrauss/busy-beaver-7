(* BSIM7_7397.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7397) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=597283524427193 ops=305969681 p=8 *)
Lemma bsim_7397_00 : halts (TM_from_str "1RB---_0RC0RF_0RD0RA_1LE0LG_1LF0LD_1RB0LE_1LD1RB") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 305969697). vm_cast_no_check (eq_refl (Some true)). Qed.
