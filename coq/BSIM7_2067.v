(* BSIM7_2067.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2067) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68361428361 ops=29588258 p=12 *)
Lemma bsim_2067_00 : halts (TM_from_str "1RB1RG_1LC0RE_0LD1LC_0LE0LD_0RF0RG_0RA---_1RA0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 29588274). vm_cast_no_check (eq_refl (Some true)). Qed.
