(* BSIM7_3538.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3538) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=56373773551080 ops=29704655 p=7 *)
Lemma bsim_3538_00 : halts (TM_from_str "1RB0RD_1LC1RF_0LE0LD_1LB1LF_1RD0LB_0RA0LG_---1LA") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 29704671). vm_cast_no_check (eq_refl (Some true)). Qed.
