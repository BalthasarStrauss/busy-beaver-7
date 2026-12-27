(* BSIM7_10583.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10583) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35272468568210 ops=25725414 p=12 *)
Lemma bsim_10583_00 : halts (TM_from_str "1RB0RF_0RC0RA_1RD1RA_1LE1RG_1RB1LF_1LE0LF_---0RF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 25725430). vm_cast_no_check (eq_refl (Some true)). Qed.
