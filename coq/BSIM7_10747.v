(* BSIM7_10747.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10747) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=104274844501108 ops=45054540 p=12 *)
Lemma bsim_10747_00 : halts (TM_from_str "1RB1LC_0RC0RB_1LD1LA_0RE---_1RB1LF_0LG0LA_1LE0RC") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.
