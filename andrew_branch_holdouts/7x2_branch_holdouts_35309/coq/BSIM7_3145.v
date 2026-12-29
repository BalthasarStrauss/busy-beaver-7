(* BSIM7_3145.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3145) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=36188301849 ops=26183466 p=12 *)
Lemma bsim_3145_00 : halts (TM_from_str "1RB1RE_1LC0RF_1RD1LB_0LG0RA_1RC0LB_1LG1RB_0LE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 26183482). vm_cast_no_check (eq_refl (Some true)). Qed.
