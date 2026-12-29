(* BSIM7_7872.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 7872) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=385002908329 ops=606250424 p=4 *)
Lemma bsim_7872_00 : halts (TM_from_str "1RB---_0RC0RG_1LD1RB_0LE1LA_1LF0RC_1LG1LD_1RE0RG") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 606250440). vm_cast_no_check (eq_refl (Some true)). Qed.
