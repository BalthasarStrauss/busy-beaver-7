(* BSIM7_6776.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6776) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=150143538377 ops=38217153 p=8 *)
Lemma bsim_6776_00 : halts (TM_from_str "1RB1LC_1RC1LB_0LA0LD_0LE0RF_0LF0LC_1RG---_1RA0RA") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 38217169). vm_cast_no_check (eq_refl (Some true)). Qed.
