(* BSIM7_15734.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 15734) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=152231364323934 ops=27271571 p=12 *)
Lemma bsim_15734_00 : halts (TM_from_str "1RB0RF_1LC0RE_1LC0LD_1LA0LG_1RF0RA_0RA0LB_0RA---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 27271587). vm_cast_no_check (eq_refl (Some true)). Qed.
