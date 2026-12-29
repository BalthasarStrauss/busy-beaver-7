(* BSIM7_12327.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 12327) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=147305820790871 ops=28599028 p=9 *)
Lemma bsim_12327_00 : halts (TM_from_str "1RB0LE_0RC1RG_1RD0LF_1LA0LA_1LD0RA_1LA---_1RA0RF") c0.
Proof. apply (accel_halts _ 9 (N.to_nat 200000) 28599044). vm_cast_no_check (eq_refl (Some true)). Qed.
