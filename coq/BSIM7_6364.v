(* BSIM7_6364.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6364) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=976879983428 ops=37484254 p=6 *)
Lemma bsim_6364_00 : halts (TM_from_str "1RB0LE_1LC0LD_1LA0RC_---1RE_1RF1LG_1LE1RC_1LB0LF") c0.
Proof. apply (accel_halts _ 6 (N.to_nat 200000) 37484270). vm_cast_no_check (eq_refl (Some true)). Qed.
