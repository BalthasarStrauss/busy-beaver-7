(* BSIM7_6347.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6347) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=26125718953 ops=115857566 p=2 *)
Lemma bsim_6347_00 : halts (TM_from_str "1RB0LE_0RC0RA_1LD0RA_1LE0LF_1LA0LD_0LG---_1RA0LD") c0.
Proof. apply (accel_halts _ 2 (N.to_nat 200000) 115857582). vm_cast_no_check (eq_refl (Some true)). Qed.
