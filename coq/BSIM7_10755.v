(* BSIM7_10755.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10755) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=460378466373384 ops=45098030 p=10 *)
Lemma bsim_10755_00 : halts (TM_from_str "1RB0RA_1LC1RA_---0LD_1RA0LE_0LG1LF_1LD0RC_1RD0LC") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 45098046). vm_cast_no_check (eq_refl (Some true)). Qed.
