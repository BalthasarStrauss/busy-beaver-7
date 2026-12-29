(* BSIM7_14010.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14010) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=43022384804 ops=23408570 p=12 *)
Lemma bsim_14010_00 : halts (TM_from_str "1RB1RE_1LC1LF_1RE1LD_0LB0LG_---1RA_1LB1RD_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23408586). vm_cast_no_check (eq_refl (Some true)). Qed.
