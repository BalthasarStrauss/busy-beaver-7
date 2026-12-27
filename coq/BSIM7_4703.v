(* BSIM7_4703.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 4703) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=63065224890 ops=31033379 p=12 *)
Lemma bsim_4703_00 : halts (TM_from_str "1RB0RB_1LC1RF_0RG1LD_0LE---_1LF1LG_0RG1LE_0LE1RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 31033395). vm_cast_no_check (eq_refl (Some true)). Qed.
