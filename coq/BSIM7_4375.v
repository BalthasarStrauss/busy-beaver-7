(* BSIM7_4375.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4375) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=45878226411889 ops=34909073 p=12 *)
Lemma bsim_4375_00 : halts (TM_from_str "1RB0LB_0LC0LD_1RG1LD_0LE0LG_1RF0RE_1LA0RE_0RE---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 34909089). vm_cast_no_check (eq_refl (Some true)). Qed.
