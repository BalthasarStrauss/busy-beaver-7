(* BSIM7_1038.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 1038) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=320839551598 ops=85024459 p=12 *)
Lemma bsim_1038_00 : halts (TM_from_str "1RB0LF_0RC0RA_0LD1RG_0LE0LG_0RF1LD_1LA0RD_0LB---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 85024475). vm_cast_no_check (eq_refl (Some true)). Qed.
