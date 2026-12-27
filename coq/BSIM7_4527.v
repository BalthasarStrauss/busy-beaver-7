(* BSIM7_4527.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4527) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=85279025556 ops=21815833 p=12 *)
Lemma bsim_4527_00 : halts (TM_from_str "1RB1LE_0RC0RD_1LA1RC_1RC0LF_1RD0LD_0LG0LB_---1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21815849). vm_cast_no_check (eq_refl (Some true)). Qed.
