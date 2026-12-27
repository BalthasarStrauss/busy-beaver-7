(* BSIM7_10029.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10029) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=101571978222085 ops=43740792 p=12 *)
Lemma bsim_10029_00 : halts (TM_from_str "1RB0LD_0RC0RF_1LD1RG_1LE---_1LA0LB_0LD1RG_0RC0RG") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 43740808). vm_cast_no_check (eq_refl (Some true)). Qed.
