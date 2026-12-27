(* BSIM7_6185.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 6185) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=68719478842 ops=34603102 p=10 *)
Lemma bsim_6185_00 : halts (TM_from_str "1RB1LA_1LC1RG_1LE1RD_---1RC_1LG1LF_0RD0LE_1RA1RG") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 34603118). vm_cast_no_check (eq_refl (Some true)). Qed.
