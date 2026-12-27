(* BSIM7_3437.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3437) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=89207518286085 ops=39144277 p=7 *)
Lemma bsim_3437_00 : halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_1RC---_1LA0LE_0RA1RG_0RF1RG") c0.
Proof. apply (accel_halts _ 7 (N.to_nat 200000) 39144293). vm_cast_no_check (eq_refl (Some true)). Qed.
