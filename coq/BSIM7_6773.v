(* BSIM7_6773.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6773) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=308835908958898 ops=36791912 p=12 *)
Lemma bsim_6773_00 : halts (TM_from_str "1RB1RD_1RC1LF_1RD0RG_0LE0LB_---1LD_1RA1LB_0LA0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 36791928). vm_cast_no_check (eq_refl (Some true)). Qed.
