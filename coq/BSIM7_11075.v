(* BSIM7_11075.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11075) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5521210797505 ops=29298993 p=12 *)
Lemma bsim_11075_00 : halts (TM_from_str "1RB0RC_0RC---_1RD1RF_0RE0RD_1LE0LA_1RA1LG_1LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29299009). vm_cast_no_check (eq_refl (Some true)). Qed.
