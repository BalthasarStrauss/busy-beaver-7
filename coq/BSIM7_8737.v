(* BSIM7_8737.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 8737) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=55659771882668 ops=40496479 p=8 *)
Lemma bsim_8737_00 : halts (TM_from_str "1RB1LF_0LC0RE_1RF0RD_1LA1RC_1RD0LA_1RG1LF_---1LE") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 40496495). vm_cast_no_check (eq_refl (Some true)). Qed.
