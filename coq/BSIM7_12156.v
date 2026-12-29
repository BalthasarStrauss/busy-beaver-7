(* BSIM7_12156.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12156) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=24741754736124 ops=29901502 p=12 *)
Lemma bsim_12156_00 : halts (TM_from_str "1RB0LE_0RC0LG_0LD1RA_1LE0LE_1LF1LD_1LA0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29901518). vm_cast_no_check (eq_refl (Some true)). Qed.
