(* BSIM7_17377.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 17377) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40144092959312 ops=24383771 p=12 *)
Lemma bsim_17377_00 : halts (TM_from_str "1RB1RF_0RC1RA_1RD0LA_1RE0RB_0LA1RB_1LG---_1LB0LG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 24383787). vm_cast_no_check (eq_refl (Some true)). Qed.
