(* BSIM7_7401.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7401) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=82055378038387 ops=21276147 p=12 *)
Lemma bsim_7401_00 : halts (TM_from_str "1RB0RC_0LC1RF_1LG1RD_1LE0LE_1RB1LD_0RB0RA_1RF---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21276163). vm_cast_no_check (eq_refl (Some true)). Qed.
