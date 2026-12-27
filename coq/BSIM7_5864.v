(* BSIM7_5864.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 5864) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=177785744072508 ops=36554006 p=10 *)
Lemma bsim_5864_00 : halts (TM_from_str "1RB1RA_0RC0RF_1LD1LE_1LE0LD_1RF1LD_0RG1RB_1RA---") c0.
Proof. apply (accel_halts _ 10 (N.to_nat 200000) 36554022). vm_cast_no_check (eq_refl (Some true)). Qed.
