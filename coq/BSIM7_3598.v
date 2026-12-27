(* BSIM7_3598.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 3598) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=990497345341291 ops=38629091 p=10 *)
Lemma bsim_3598_00 : halts (TM_from_str "1RB0LD_1RC0RE_1LA0RF_0RC0LE_1RA0LF_1RD1RG_1LA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 38629107). vm_cast_no_check (eq_refl (Some true)). Qed.
