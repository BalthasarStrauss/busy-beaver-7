(* BSIM7_2659.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2659) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=50734088973824 ops=34785895 p=12 *)
Lemma bsim_2659_00 : halts (TM_from_str "1RB1LD_0RC---_1RD1RB_0RE0LE_1LF1RC_1LG0LF_0RA0RD") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34785911). vm_cast_no_check (eq_refl (Some true)). Qed.
