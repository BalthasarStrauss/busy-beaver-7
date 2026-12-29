(* BSIM7_14007.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 14007) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=40280143389789 ops=23379761 p=12 *)
Lemma bsim_14007_00 : halts (TM_from_str "1RB0LF_0LC0RD_0RE1LD_1LB0LE_1LF---_1LA0RG_0RF1RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 23379777). vm_cast_no_check (eq_refl (Some true)). Qed.
