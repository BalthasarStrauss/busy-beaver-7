(* BSIM7_6192.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6192) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=500274818675664 ops=96474317 p=12 *)
Lemma bsim_6192_00 : halts (TM_from_str "1RB0RA_0LC0LE_---1RD_1LE1LG_0LF0RF_1RA1LD_0LD1LB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 96474333). vm_cast_no_check (eq_refl (Some true)). Qed.
