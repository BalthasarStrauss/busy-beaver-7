(* BSIM7_16236.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 16236) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=61572693099247 ops=21038073 p=12 *)
Lemma bsim_16236_00 : halts (TM_from_str "1RB1LD_1RC0RD_0RD0RD_1LE1RB_1LF1LG_1LA0LE_0LC---") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 21038089). vm_cast_no_check (eq_refl (Some true)). Qed.
