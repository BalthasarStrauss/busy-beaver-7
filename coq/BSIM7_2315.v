(* BSIM7_2315.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 2315) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=41097291152039 ops=32378849 p=12 *)
Lemma bsim_2315_00 : halts (TM_from_str "1RB0RG_0RC1RA_0RD0RB_1LE---_0LD1LF_1LG1LF_1RB0LF") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 32378865). vm_cast_no_check (eq_refl (Some true)). Qed.
