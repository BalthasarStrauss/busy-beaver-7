(* BSIM7_8790.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8790) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=80600872128392 ops=40520855 p=12 *)
Lemma bsim_8790_00 : halts (TM_from_str "1RB0LA_1RC0RF_1RD1LG_1LE---_0RF1RE_1LG1RA_0LC0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 40520871). vm_cast_no_check (eq_refl (Some true)). Qed.
