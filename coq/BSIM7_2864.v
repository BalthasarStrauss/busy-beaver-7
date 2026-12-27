(* BSIM7_2864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=96502487086389 ops=35888781 p=12 *)
Lemma bsim_2864_00 : halts (TM_from_str "1RB0LE_1RC1LD_1LB0RA_1RG0LA_0LF1LD_---1LD_1LA1LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 35888797). vm_cast_no_check (eq_refl (Some true)). Qed.
