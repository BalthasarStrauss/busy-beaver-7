(* BSIM7_16729.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16729) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=91473715099557 ops=21150348 p=9 *)
Lemma bsim_16729_00 : halts (TM_from_str "1RB1LA_1RC1LC_1RD0LC_0RE---_1RF0RA_1LG1RC_0RC1LF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 21150364). vm_cast_no_check (eq_refl (Some true)). Qed.
