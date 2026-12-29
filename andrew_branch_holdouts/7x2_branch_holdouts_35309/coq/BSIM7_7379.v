(* BSIM7_7379.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7379) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=587642635472974 ops=294712500 p=8 *)
Lemma bsim_7379_00 : halts (TM_from_str "1RB0LE_0RC0RA_0RD1RG_1LE0LF_1LA0LD_1LD0RA_0LB---") c0.
Proof. apply (accel_halts _ 8 (N.to_nat 200000) 294712516). vm_cast_no_check (eq_refl (Some true)). Qed.
