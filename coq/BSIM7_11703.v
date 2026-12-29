(* BSIM7_11703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 11703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=35804372028 ops=22562455 p=12 *)
Lemma bsim_11703_00 : halts (TM_from_str "1RB1LF_1LC1LF_0RF1LD_0RE1LE_---1LB_0LB1RG_1RF0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 22562471). vm_cast_no_check (eq_refl (Some true)). Qed.
