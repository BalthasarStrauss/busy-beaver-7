(* BSIM7_10745.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10745) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=130343577765763 ops=45054540 p=12 *)
Lemma bsim_10745_00 : halts (TM_from_str "1RB0LA_0LC0RC_1RD1LA_1LA0RE_1LA0RF_1LB1RG_0LD---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 45054556). vm_cast_no_check (eq_refl (Some true)). Qed.
