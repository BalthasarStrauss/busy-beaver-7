(* BSIM7_2189.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2189) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=5514618089605 ops=10237184 p=12 *)
Lemma bsim_2189_00 : halts (TM_from_str "1RB1LC_1RC---_1RD1RC_1LE1LD_0RF0LD_0RA0LG_1RG0RE") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 10237200). vm_cast_no_check (eq_refl (Some true)). Qed.
