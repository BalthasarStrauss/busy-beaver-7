(* BSIM7_10698.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10698) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=135116091309616 ops=44840130 p=4 *)
Lemma bsim_10698_00 : halts (TM_from_str "1RB1LF_1LC0RB_0RE0LD_0LE1RG_1LA0RF_1LD0LC_---0RF") c0.
Proof. apply (accel_halts _ 4 (N.to_nat 200000) 44840146). vm_cast_no_check (eq_refl (Some true)). Qed.
