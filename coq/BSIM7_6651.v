(* BSIM7_6651.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6651) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=6526947986943 ops=20909965 p=8 *)
Lemma bsim_6651_00 : halts (TM_from_str "1RB1RD_1LC---_0LE1RD_0RC1RD_1LF0RB_1RC1LG_1LA0LF") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 20909981). vm_cast_no_check (eq_refl (Some true)). Qed.
