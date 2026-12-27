(* BSIM7_1934.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1934) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=22163003261 ops=27987258 p=12 *)
Lemma bsim_1934_00 : halts (TM_from_str "1RB1LA_1LC0RE_0LE1LD_0LB0LF_0RA0RF_1LG1RA_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27987274). vm_cast_no_check (eq_refl (Some true)). Qed.
