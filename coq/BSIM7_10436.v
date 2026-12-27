(* BSIM7_10436.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10436) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22979877378373 ops=44529420 p=12 *)
Lemma bsim_10436_00 : halts (TM_from_str "1RB0RC_1LC1RE_0LE0LD_1LC1LG_0RA0RF_1RA0RD_1LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44529436). vm_cast_no_check (eq_refl (Some true)). Qed.
