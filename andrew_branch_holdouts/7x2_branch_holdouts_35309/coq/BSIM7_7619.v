(* BSIM7_7619.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7619) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=15653524462 ops=416813184 p=10 *)
Lemma bsim_7619_00 : halts (TM_from_str "1RB0RB_1LC1RA_1LA1RD_1LE0LC_0LF0LD_0RC1LG_---0LA") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 416813200). vm_cast_no_check (eq_refl (Some true)). Qed.
