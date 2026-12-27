(* BSIM7_2547.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2547) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=49873625328813 ops=22508238 p=12 *)
Lemma bsim_2547_00 : halts (TM_from_str "1RB1LG_1RC1RA_1RD0RC_0LE1LD_1LA1LF_1RB0LF_---0RB") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22508254). vm_cast_no_check (eq_refl (Some true)). Qed.
