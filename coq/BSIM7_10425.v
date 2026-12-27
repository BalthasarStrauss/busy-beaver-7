(* BSIM7_10425.v — 1 axiom-free machine-checked BB(7) BlockSim72 proofs (shard 10425) *)
From BusyCoq Require Import Individual72 BlockSim72.
Require Import String PArith NArith List. Import ListNotations. Open Scope string.

(* BlockSim72 HALT steps=78206153184675 ops=44517555 p=12 *)
Lemma bsim_10425_00 : halts (TM_from_str "1RB---_0RC0LC_1LD1RF_0LE0LD_1RB1LD_1RB0RG_1LC0RA") c0.
Proof. apply (accel_halts _ 12 (N.to_nat 200000) 44517571). vm_cast_no_check (eq_refl (Some true)). Qed.
